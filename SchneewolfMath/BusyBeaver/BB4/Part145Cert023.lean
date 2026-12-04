import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2108M : Machine 4 := unpackMachine4 830628477
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0d003c4300d0c0333ff03ffc03c0cccfc0f0f03f3c33c30000c33030cfcc0f3f0
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf303cf800f3000f8cf320fcc80c3e330c83fcd300c833cd30334cccd33f343332
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 1086628477
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1303343fcc0cf300fcc003c403f003fc0f0f0000c330303f3c0300c
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffcc0cf303ff8cffe0cfccccfe00ff80f3e300c83332303f8c3fe
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 1150628477
noncomputable def c2110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4c0cd0c3303ccc003c433f00ffc0f0f0000c330303f3c0300c
noncomputable def c2110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf30f3cc0f3e33cf830f30ccc80f320cf340fcd300c8c03e
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2110t⟩
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tl.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tr.values = true := by
  decide +kernel
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 1214628477
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f2300c83332303343fcc003c433cd0f330300c0c330f0f0000c330303f3c033cc
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30cfcc0ff3033cccffe0c3cc3cf330ff8ccfe00ff8cf3e300f80f3e303f80ffe
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 1278628477
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff303cf8c0320ccc80cf330334300c003c4f0f0000c330303f3c033cd
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 69036477
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ccc03c70f1c3c0c0c00c0c3003c0ccc
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c3370323fc7ff1033700e
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 72236477
noncomputable def c2114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c2114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c3370323fc7ff1033700e
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2114t⟩
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tl.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tr.values = true := by
  decide +kernel
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 75436477
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7ccc03c70f1c3c0c0c00c0c3003c0ccc
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf0300cb032ffc40cdc33700e
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 78636477
noncomputable def c2116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7ccc03c70f1c3c0c0c00c0c3003c0ccc
noncomputable def c2116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c0cb00effc40cdc334003
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2116t⟩
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tl.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tr.values = true := by
  decide +kernel
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 94636477
noncomputable def c2117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c40f13333cccc3c70f03030c3000c303003c3c0c
noncomputable def c2117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303300fc03cc0f0cdc0cbff1cfc4ff1033700e
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2117t⟩
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tl.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tr.values = true := by
  decide +kernel
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 101036477
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ccc03c70f1c3c0c0c00c0c3003c0ccc
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c3370323fc7ff1033703e
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 110636477
noncomputable def c2119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c40f13333cccc3c70f03030c3000c303003c3c0c
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03300c303cc0f0cdc0cbff1cfc4ff1033703e
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2119t⟩
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 120236477
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f3300f1c3c4c0cf0300f000c0c30c3c0ccc
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f03e0c0f30303370cdcfc4ff1ffc7032
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 123436477
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1f3300f1c3c4c0cf0300f000c0c30c3c0ccc
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f03e0c0f303c0c8cf2ffc40cdc337cf2
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 126636477
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1f3300f1c3c700c30300f000c0c30c3c0ccc
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3cc0cf03fc0f032c0fb0cdffc40cd00c8303
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 129836477
noncomputable def c2123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f0cdc0c830303c70f100c0c3030300cd
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2123t⟩
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  decide +kernel
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 193836477
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0f0f2c0c80f20c0f0f10334c0c00c0c3003c70cd
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 1537836477
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c00f3c0c303cc0c0c3c3370f10334c0c00c0c3003c7032
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 2817836477
noncomputable def c2126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0f0320c0cf0303340f1c3c4c0c00c0c3000c70cd
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2126t⟩
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  decide +kernel
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 4097836477
noncomputable def c2127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0f0320c0cf03c3370f10334c0c00c0c3003c4032
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2127t⟩
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  decide +kernel
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 7937836477
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4c0c00c303030c3c0c
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c0c3c30f303c3370320c0cf03
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 10497836477
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0f0320c0cf03c3370f10334c0c00c0c3003c4032
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 14337836477
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c0c303cc0c0c3c3370f10334c0c00c0c3003c7032
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 15617836477
noncomputable def c2131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd3337cf1c3c4cf10337c0c30c7c3000c0c3030300f1
noncomputable def c2131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f00fc33fccfff03030f303c0c83033c0f0c3
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2131t⟩
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  decide +kernel
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 16897836477
noncomputable def c2132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303230c8ccd03370cdf337c0c03c7c3000c0c3030330f1
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f00fc33fccfff03030f303f3c83033c0f0c3
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2132t⟩
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tl.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 22017836477
noncomputable def c2133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c0c303cc0c0c3c3370f10334c0c00c0c3003c7032
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2133t⟩
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  decide +kernel
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 23297836477
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30f303c3c83033c0f03203370cd03c403030c0c0cc3c40f2
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 385836477
noncomputable def c2135tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30333ff00c03333f0cf3c033f00ffc330f0cfcc030f0cf0c00030cc0c00c30cccc03cf0
noncomputable def c2135tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c330303c0c0f3200cc8c33233cc8c03203f34cfcd00f3400f130334cccd30f34cc32
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2135t⟩
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135tl.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135tr.values = true := by
  decide +kernel
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 449836477
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4300c0f03333f0cc3c33cf0cffc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c03030cc0ccf32330c8c3320000ccfcd33334c3cd3033400f10303400cd03334c032
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 2) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 2) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 2) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 517036477
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1cc030330cccc330330000c3303000cc0300c
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0ccc0e0cc0cc0f2333c4c0cd300c80c0e
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 520236477
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33103cc433f00ffc0300c0fcc030f0000c330300ccc03cf0
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c0c0e00c0c330303f34c032303340ccd00f340c32
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 523436477
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf13033433f00ffc0300c0fcc030f0000c330300ccc03cf0
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c0c0e00c0c3303030c8033200f340fcd300c80f32
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 526636477
noncomputable def c2140t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c3303300c80c320303800f1303343330000c330300c0300ccd
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2140t⟩
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140t.values = true := by
  decide +kernel
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 533036477
noncomputable def c2141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c0f0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c2141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0cc33233cc80c0e33f34c03230334cccd30f34cc32
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2141t⟩
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 2) c2141tl.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 2) c2141tr.values = true := by
  decide +kernel
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 2) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 536236477
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4300c0f03333f0cc3c33cf0cffc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0300c0c330333cc8cc3230cc80c0e300c8c3cd33f340ccd00334c0cd333340c32
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 539436477
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4300c0f03333f0cc3c33cf0cffc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0300c0c330333cc8cc3230cc80c0e300c8cfcd000c8cccd303340ccd30f340c32
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 542636477
noncomputable def c2144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4300c0f03333f0cc3c33cf0cffc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c03030cc0c0c0e30cc8cf320000c0c32000c8c03230f34c0cd03334cccd33f34cc32
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2144t⟩
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 2) c2144tl.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 2) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 2) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 549036477
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c3303300c80c32030f800f1303343330000c330300c0300ccd
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 2) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 558636477
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cc032030f800f1000c330300c030c0cd
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 565036477
noncomputable def c2147tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c33f30003c030f00ccc33330000c33030cf0c03f30
noncomputable def c2147tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c3303ccc003c4300ccf3c333f0cffc03c0c
noncomputable def c2147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c2147tll c2147tlr
noncomputable def c2147trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332300c80c32330c8c3cd03334cccd00f34cfcd
noncomputable def c2147trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0300c0c330303c0cc33e300f80c3e330f8cf3e
noncomputable def c2147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c2147trl c2147trr
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2147t⟩
theorem c2147tll_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tll.values = true := by
  decide +kernel
theorem c2147tlr_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tlr.values = true := by
  decide +kernel
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c2147tll c2147tlr (by decide +kernel) c2147tll_closed c2147tlr_closed
theorem c2147trl_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147trl.values = true := by
  decide +kernel
theorem c2147trr_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147trr.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c2147trl c2147trr (by decide +kernel) c2147trl_closed c2147trr_closed
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 568236477
noncomputable def c2148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c0f0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c2148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0cc33233cc80c3e33f34c03230334cccd30f34cc32
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2148t⟩
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tl.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tr.values = true := by
  decide +kernel
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 571436477
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03000f1ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0ccf32003c80c3e300c8cc3233334c3cd33f34c332
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 574636477
noncomputable def c2150tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c03f30cfcc03330000c33030cf0c33330
noncomputable def c2150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303343c0c003c73ff00f3c33cf0ccfc0300c
noncomputable def c2150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c2150tll c2150tlr
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c0f030fc0c030333cc80c3e0cc0c0332030c8cc3233f34cccd00f34c3cd300c8c332
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2150t⟩
theorem c2150tll_closed : every (GhostNGram.checkLocal c2150M c2150S 2) c2150tll.values = true := by
  decide +kernel
theorem c2150tlr_closed : every (GhostNGram.checkLocal c2150M c2150S 2) c2150tlr.values = true := by
  decide +kernel
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 2) c2150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c2150tll c2150tlr (by decide +kernel) c2150tll_closed c2150tlr_closed
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 2) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 2) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 1857836477
noncomputable def c2151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1cc030330cccc330330000c3303000cc0300c
noncomputable def c2151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303f33030303cc0f2333c4c0cd300c83303
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2151t⟩
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151tl.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151tr.values = true := by
  decide +kernel
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 3137836477
noncomputable def c2152tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0cc3c33330000c33030cf0c33f30
noncomputable def c2152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc43c0c00cc73ff00cfc333f00ffc0300c
noncomputable def c2152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c2152tll c2152tlr
noncomputable def c2152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c0f030fc0c0c0333cc800030cc0ccc3233f34c03230f34c0cd3333403cd03f34c332
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2152t⟩
theorem c2152tll_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152tll.values = true := by
  decide +kernel
theorem c2152tlr_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152tlr.values = true := by
  decide +kernel
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c2152tll c2152tlr (by decide +kernel) c2152tll_closed c2152tlr_closed
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152tr.values = true := by
  decide +kernel
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 4417836477
noncomputable def c2153tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0cc3c33330000c33030cf0c33f30
noncomputable def c2153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303343c0c003c73ff00cfc333f00ffc0300c
noncomputable def c2153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c2153tll c2153tlr
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c0f030fc0c0c0333cc800030cc0cc332330c8033233f3403cd30f340fcd300c80f32
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2153t⟩
theorem c2153tll_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153tll.values = true := by
  decide +kernel
theorem c2153tlr_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153tlr.values = true := by
  decide +kernel
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c2153tll c2153tlr (by decide +kernel) c2153tll_closed c2153tlr_closed
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 8257836477
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c0f0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030303cc33233cc8330333f34c03230334cccd30f34cc32
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 10817836477
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd0f03000f1cffc33cf0ccfc0300ccfcc33c30cccc33030000c030300f0c330f0
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c0c0f00c0c00030300c330330cc8c032330c8cfcd33334c3cd000c8cf32
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 22337836477
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c0f0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03030fcc33233cc8330333f34c03230334cccd30f34cc32
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 23617836477
noncomputable def c2157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03000f1ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c2157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03030fccf32003c83303300c8cc3233334c3cd33f34c332
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2157t⟩
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tl.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tr.values = true := by
  decide +kernel
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 8385836477
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc0300cccfc0f3f0cffc33f303c3c00c30000c33030cf0c0fcf0
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f330c8cf320cccccfcd0ff34cccd003c4c0cd0cf34c032
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 10945836477
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c003c4fcf00cfc03ff00c3c0f0f0000c330300fcc03cf0
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c03330cccc0f3303f34c0320333403cd0cf340c32
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 2) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 769836477
noncomputable def c2160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33c0c80cdc33433333c40f1c3c4c0c00c0c30f033cf1
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2160t⟩
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  decide +kernel
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 833836477
noncomputable def c2161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f3cb03233c833303340f1c3c4c0c00c0c30f0330cd
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2161t⟩
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  decide +kernel
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 2177836477
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4c0c00c303030c3c0c
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333c3370320cccf33
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 3457836477
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf0cdc3c40cdc0c403030c0c0c03c7032
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 4737836477
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff33c3370f10334c0c00c0c3003c7032
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 8577836477
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf0cdc3c40cdf03003030c0c0c03c7032
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 16257836477
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd3337cf1c3c4cf10337c0cf0c7c3000c0c3030300f1
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fc33fccfff3333cf333c0c83333ccfcf3
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 17537836477
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3032f0c8ccd03370cdf337c0c03c7c3000c0c3030330f1
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fc33fccfff3333cf333f3c83333ccfcf3
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 22657836477
noncomputable def c2168tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf13f3c40cf1fcc3000f10f3c4330cccc30300c000c33030cc030f30c
noncomputable def c2168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf334fccd33337cccd0f334f0cdfc33430cd30337c0cdcc3340ccd
noncomputable def c2168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2168tll c2168tlr
noncomputable def c2168trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ccf0f3cccccf333fcccfccf200ccfc0f2300c8c0f2333c83333
noncomputable def c2168trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33ff0cfc333fcccfff03f00cfffcf30f3ccfcf33c0fcc33f
noncomputable def c2168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c2168trl c2168trr
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2168t⟩
theorem c2168tll_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tll.values = true := by
  decide +kernel
theorem c2168tlr_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tlr.values = true := by
  decide +kernel
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2168tll c2168tlr (by decide +kernel) c2168tll_closed c2168tlr_closed
theorem c2168trl_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168trl.values = true := by
  decide +kernel
theorem c2168trr_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168trr.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c2168trl c2168trr (by decide +kernel) c2168trl_closed c2168trr_closed
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 2) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 1029036477
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccc003c430cc033330ccc003c0300c000c30030cc0c3300c
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccc030ec0c38333330334c032303c403f1c0fc4c00e
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 1032236477
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333330334c03200c380ccc000c330300c03000f1
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 1035436477
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccc032003c8030e0333000f1000c330300c030c0cd
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 1045036477
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c033333ff0cf3c333f00c0333330cfcc00c30000c33030cf0c330f0
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f3333cc8030e03c38c032330c8c3cd30334cccd33f34c332
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 1054636477
noncomputable def c2173tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc330f0cf3c333f0cccc33f30000c33030cf0c000f0
noncomputable def c2173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccd003c403f1303340ccc0f03000cc0c3303ccc
noncomputable def c2173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2173tll c2173tlr
noncomputable def c2173trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0e00038c00e03038c33233f34c032330c8cf32
noncomputable def c2173trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33030cc3c330cccc003330c380f0e33c383033
noncomputable def c2173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c2173trl c2173trr
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2173t⟩
theorem c2173tll_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173tll.values = true := by
  decide +kernel
theorem c2173tlr_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173tlr.values = true := by
  decide +kernel
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2173tll c2173tlr (by decide +kernel) c2173tll_closed c2173tlr_closed
theorem c2173trl_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173trl.values = true := by
  decide +kernel
theorem c2173trr_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173trr.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c2173trl c2173trr (by decide +kernel) c2173trl_closed c2173trr_closed
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 2) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 1061036477
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccc0c3300ccccffc333f00ffc0300ccf3c00cf00f3c030f0000c33030cc3c033f0
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f330cccc0f3303cf8033e30cf8cf3e300c80fcd33f3403cd00fc4c0cd30f34c03e
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 1064236477
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1f33303ccccf3300cccc3330300c000c330303c030cccc
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333333cccf033e30cf83333300cbc032cc3c4c0cdf0334033e
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 2) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 1067436477
noncomputable def c2176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1f33303ccccf3300cccc3330300c000c330303c030cccc
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333333cccf033e30cf833330c3cb30f2f0334c032f00c8033e
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c2176t⟩
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tl.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 1077036477
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c430cc033303ccc033c03cf0000c330300c3c0300c
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0f3e33cf83333300f8033e3033403cd300c8c33e
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 1080236477
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1ccc300ccc33333300c000c330300c030330c
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccf033e0ccccc0f2333c4c0cd300c8033e
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 1083436477
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1ccc300ccc33333300c000c330300c030330c
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccf033e0ccccccf2300c8c0f2033c8033e
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 2) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 2) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 2) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 1086636477
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0cd03f303fcc003c4300c0333003f0000c3303003fc033cc
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff30cccc0cf30cfccc3fe03ff8ccfe00cf8c0fe00ff8cffe
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 1089836477
noncomputable def c2181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c7330c003c7300c000c330300c030330c
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330ccccc0f203334cccd300c8ccf2
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2181t⟩
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tl.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 1157036477
noncomputable def c2182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c0c3300c3fc000c30300f033c033000c0c303cc03f0
noncomputable def c2182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3c43f1cfc43cc3f300cc3c33f0c33300f1
noncomputable def c2182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2182tll c2182tlr
noncomputable def c2182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc800e33cbcf20fcb33203cb032cf340320ccb0f2
noncomputable def c2182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33cf38333ccccccef3380ce0c3b30ec3383ce
noncomputable def c2182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2182trl c2182trr
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2182t⟩
theorem c2182tll_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tll.values = true := by
  decide +kernel
theorem c2182tlr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tlr.values = true := by
  decide +kernel
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2182tll c2182tlr (by decide +kernel) c2182tll_closed c2182tlr_closed
theorem c2182trl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182trl.values = true := by
  decide +kernel
theorem c2182trr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182trr.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2182trl c2182trr (by decide +kernel) c2182trl_closed c2182trr_closed
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 1160236477
noncomputable def c2183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f33c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c2183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f3430dcc340cd0fc400d0cc40f1c3c700d
noncomputable def c2183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2183tll c2183tlr
noncomputable def c2183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec33b3f2c03b30ec3c8cf2c0cb33203cbcf2
noncomputable def c2183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0ccc33f33b3ce00cfc33
noncomputable def c2183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2183trl c2183trr
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2183t⟩
theorem c2183tll_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tll.values = true := by
  decide +kernel
theorem c2183tlr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tlr.values = true := by
  decide +kernel
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2183tll c2183tlr (by decide +kernel) c2183tll_closed c2183tlr_closed
theorem c2183trl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183trl.values = true := by
  decide +kernel
theorem c2183trr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183trr.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2183trl c2183trr (by decide +kernel) c2183trl_closed c2183trr_closed
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 1163436477
noncomputable def c2184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c2184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cf34032c0cb0cd03c70f103343cd
noncomputable def c2184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2184tll c2184tlr
noncomputable def c2184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3800ec03830ef3c83f203cb0f233cb3f2
noncomputable def c2184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc3cec338ccef33b3ce
noncomputable def c2184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2184trl c2184trr
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2184t⟩
theorem c2184tll_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tll.values = true := by
  decide +kernel
theorem c2184tlr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tlr.values = true := by
  decide +kernel
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2184tll c2184tlr (by decide +kernel) c2184tll_closed c2184tlr_closed
theorem c2184trl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184trl.values = true := by
  decide +kernel
theorem c2184trr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184trr.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2184trl c2184trr (by decide +kernel) c2184trl_closed c2184trr_closed
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 1173036477
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1033c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ccccc0cce333380333303c80cf203334cccd300c8ccf2
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 1182636477
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30337330c003c7300c000c330300c030330c
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330cccc0cce303c80cf2333c8ccce
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 1189036477
noncomputable def c2187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf030cf000c0c303cc0ff0
noncomputable def c2187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370cd0f370f13330fcc03c40cd
noncomputable def c2187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2187tll c2187tlr
noncomputable def c2187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb3f2c0f8cf2ccc80f2c3cbcf2
noncomputable def c2187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccf3fec3f8cfef3f8333
noncomputable def c2187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2187trl c2187trr
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2187t⟩
theorem c2187tll_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tll.values = true := by
  decide +kernel
theorem c2187tlr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tlr.values = true := by
  decide +kernel
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2187tll c2187tlr (by decide +kernel) c2187tll_closed c2187tlr_closed
theorem c2187trl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187trl.values = true := by
  decide +kernel
theorem c2187trr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187trr.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2187trl c2187trr (by decide +kernel) c2187trl_closed c2187trr_closed
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 1195436477
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cbc0cd300cbc032fc03000f1000c330300c030c0cd
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccffcfe0ccccf333033f83cfe0ccf8f33efccf8fcfe
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 1205036477
noncomputable def c2189tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc0300c0cfc333f00ffc03cf0cf3c030f0000c33030cc3c003f0
noncomputable def c2189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fcc003c433ccccf303fcccfc3330cc0cc33330c0fc333ccc
noncomputable def c2189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c2189tll c2189tlr
noncomputable def c2189trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fc8c03e033c8ccf230fc8cfcd300c8c3cd3033403cd03f34c0f2
noncomputable def c2189trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33cfccc3333ccccc0f33333f8c3fe33cf8c0fe033f8cffe
noncomputable def c2189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c2189trl c2189trr
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2189t⟩
theorem c2189tll_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tll.values = true := by
  decide +kernel
theorem c2189tlr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tlr.values = true := by
  decide +kernel
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c2189tll c2189tlr (by decide +kernel) c2189tll_closed c2189tlr_closed
theorem c2189trl_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189trl.values = true := by
  decide +kernel
theorem c2189trr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189trr.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c2189trl c2189trr (by decide +kernel) c2189trl_closed c2189trr_closed
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 1208236477
noncomputable def c2190tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55c9b55d90150000e476d14000391d0000000ca040558072b645ad601cad9000049af2812ad63936d51768800040c000a3936cf2283800018000000000600a838000180000a00010316b58e4db54
noncomputable def c2190tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x176880726a35aec000e32800280726a35aec3936b196bb0072cb62aec3936b18abb00038ca00003935e580540000382b4500000e08ab58e595d95ad726d57640028e595d95ad6396576405b0072cb6
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735993091545) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439340018000), (unpackWindows 10 3 5 0x16bb15765da2b5acab580abb45002a00028000), c2190t⟩
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tl.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tr.values = true := by
  decide +kernel
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735993091545) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 1211436477
noncomputable def c2191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c2191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc83cdcf37032c3c40cd3f33fcc03c70cd
noncomputable def c2191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2191tll c2191tlr
noncomputable def c2191trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbff2c0fb33e0fcb3f2c3c8cf2f3c8ff2
noncomputable def c2191trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33cff8ffe33fbcfe0ffbffe
noncomputable def c2191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2191trl c2191trr
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2191t⟩
theorem c2191tll_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tll.values = true := by
  decide +kernel
theorem c2191tlr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tlr.values = true := by
  decide +kernel
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2191tll c2191tlr (by decide +kernel) c2191tll_closed c2191tlr_closed
theorem c2191trl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191trl.values = true := by
  decide +kernel
theorem c2191trr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191trr.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2191trl c2191trr (by decide +kernel) c2191trl_closed c2191trr_closed
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 1214636477
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f8c0cd300c80ff20cf303fcc000c330300c03000f1
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcccffe333f8c3fe03ff83333
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 2497836477
noncomputable def c2193t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cc032003c8333300c3000f1000c330300c030c0cd
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2193t⟩
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193t.values = true := by
  decide +kernel
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
