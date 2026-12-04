import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1389M : Machine 4 := unpackMachine4 937009297
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x200edb2d0000000c80400036cd2015b9600024748b70012a2c000000006000458007690000076d9a400458000201
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16ea00008cb8a52000120e91480004837522000120c0021db65b622c80000e08002000058e22dc001d6d92948000483
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657236825) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6c03b40038000), (unpackWindows 9 3 5 0x2dd4752245b8045d2298a5294a40020000), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657236825) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 1193009297
noncomputable def c1390tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c0c333f03fc000c3cc0cf000c0330ccc03f0
noncomputable def c1390tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d03373c13f04c0dc304cc13004f0103043c1
noncomputable def c1390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1390tll c1390tlr
noncomputable def c1390trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200f80f2c3c83f23f3703233343cdcf37332
noncomputable def c1390trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f3c3f83fe0cfb33e03fb3fe
noncomputable def c1390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1390trl c1390trr
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1390t⟩
theorem c1390tll_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tll.values = true := by
  decide +kernel
theorem c1390tlr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tlr.values = true := by
  decide +kernel
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1390tll c1390tlr (by decide +kernel) c1390tll_closed c1390tlr_closed
theorem c1390trl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390trl.values = true := by
  decide +kernel
theorem c1390trr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390trr.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1390trl c1390trr (by decide +kernel) c1390trl_closed c1390trr_closed
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 105009397
noncomputable def c1391tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300c33c0ff0003333000c30300cc0f30
noncomputable def c1391tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3304fc130340c1cc30c013c070c1
noncomputable def c1391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1391tll c1391tlr
noncomputable def c1391trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3cb3cdc334ccd0f34fcd
noncomputable def c1391trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f0fec0f833eccfb3fe
noncomputable def c1391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1391trl c1391trr
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1391t⟩
theorem c1391tll_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tll.values = true := by
  decide +kernel
theorem c1391tlr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tlr.values = true := by
  decide +kernel
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1391tll c1391tlr (by decide +kernel) c1391tll_closed c1391tlr_closed
theorem c1391trl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391trl.values = true := by
  decide +kernel
theorem c1391trr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391trr.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1391trl c1391trr (by decide +kernel) c1391trl_closed c1391trr_closed
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 169009397
noncomputable def c1392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300c0c30ff00fc33f000300f0c3c333000c03303cc0cf0
noncomputable def c1392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc1c304cc10f073013c04c0100070010c040c1
noncomputable def c1392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1392tll c1392tlr
noncomputable def c1392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c833200cb032ccc83cdcf370cd3c340cd3334fcd
noncomputable def c1392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc030ffb3fe000f33e03fb03ecfc803e0cfb0fe
noncomputable def c1392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1392trl c1392trr
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1392t⟩
theorem c1392tll_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tll.values = true := by
  decide +kernel
theorem c1392tlr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tlr.values = true := by
  decide +kernel
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1392tll c1392tlr (by decide +kernel) c1392tll_closed c1392tlr_closed
theorem c1392trl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392trl.values = true := by
  decide +kernel
theorem c1392trr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392trr.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1392trl c1392trr (by decide +kernel) c1392trl_closed c1392trr_closed
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 233009397
noncomputable def c1393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c0c30cf03fc000c3cc00f000c0330ccc30f0
noncomputable def c1393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c373c13f04c0dc304cc13004f0103043c1
noncomputable def c1393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1393tll c1393tlr
noncomputable def c1393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfcb0320ccb332cf34fcdc334ccd0f34032
noncomputable def c1393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3fe000f00303fb0fec0f833eccf83fe
noncomputable def c1393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1393trl c1393trr
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1393t⟩
theorem c1393tll_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tll.values = true := by
  decide +kernel
theorem c1393tlr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tlr.values = true := by
  decide +kernel
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1393tll c1393tlr (by decide +kernel) c1393tll_closed c1393tlr_closed
theorem c1393trl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393trl.values = true := by
  decide +kernel
theorem c1393trr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393trr.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1393trl c1393trr (by decide +kernel) c1393trl_closed c1393trr_closed
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 297009397
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11603be5a40003f4f2015c960002c7400200efd2d22e4005b0b00458000201000000006000458007790000077e9e400000003201
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22e0005998e0ca000040301160b6212d7060000a5b4210000100e8840000403000800016388b900075be000877e96f99440000403
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597537325954) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1dfa002c03bc0038000), (unpackWindows 10 3 5 0x20ca117222e0b830045b288a21084200020000), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597537325954) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 425009397
noncomputable def c1395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cc0cf03fc033000c303030c3330
noncomputable def c1395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc304cc13f04f010c3330c30040c1
noncomputable def c1395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1395tll c1395tlr
noncomputable def c1395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f23f37032ccc83cd03370cd33373cd
noncomputable def c1395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8003c00f33e00fb03e0cfb0fe
noncomputable def c1395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1395trl c1395trr
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1395t⟩
theorem c1395tll_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tll.values = true := by
  decide +kernel
theorem c1395tlr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tlr.values = true := by
  decide +kernel
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1395tll c1395tlr (by decide +kernel) c1395tll_closed c1395tlr_closed
theorem c1395trl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395trl.values = true := by
  decide +kernel
theorem c1395trr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395trr.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1395trl c1395trr (by decide +kernel) c1395trl_closed c1395trr_closed
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 489009397
noncomputable def c1396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3300cc3c0cf03fc33303cc0c3000c30300cc00f0
noncomputable def c1396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0400d33043c1cf04f010307001cc3000130070c1
noncomputable def c1396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1396tll c1396tlr
noncomputable def c1396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb3323f34032c0c8ccd0f340cd3034f0dc3373cd
noncomputable def c1396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc030ffb3fe000f33e03fb03ecfc803e0cfb0fe
noncomputable def c1396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1396trl c1396trr
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1396t⟩
theorem c1396tll_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tll.values = true := by
  decide +kernel
theorem c1396tlr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tlr.values = true := by
  decide +kernel
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1396tll c1396tlr (by decide +kernel) c1396tll_closed c1396tlr_closed
theorem c1396trl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396trl.values = true := by
  decide +kernel
theorem c1396trr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396trr.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1396trl c1396trr (by decide +kernel) c1396trl_closed c1396trr_closed
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 553009397
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330c3fc000cc0300f0c3c333000c03303cc0cf0
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cdcf04fc130370c13304f01c330c0103043c1
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ecccb0f2cfc8032c0cb3cd33343cd3f34c32
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c3030ffb3feccf80fec3f8003
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 745009397
noncomputable def c1398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3033c0ff00cc333000c0c30f0c0f30
noncomputable def c1398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc304cc13f04f010c3330c30040c1
noncomputable def c1398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1398tll c1398tlr
noncomputable def c1398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f23f37032ccc83cd03370cd33373cd
noncomputable def c1398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cff8033c0cf33e00fb03e0cfb0fe
noncomputable def c1398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1398trl c1398trr
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1398t⟩
theorem c1398tll_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tll.values = true := by
  decide +kernel
theorem c1398tlr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tlr.values = true := by
  decide +kernel
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1398tll c1398tlr (by decide +kernel) c1398tll_closed c1398tlr_closed
theorem c1398trl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398trl.values = true := by
  decide +kernel
theorem c1398trr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398trr.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1398trl c1398trr (by decide +kernel) c1398trl_closed c1398trr_closed
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 809009397
noncomputable def c1399tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f00f3c33f300c3c330f0cccc00f30000c003300ccc03f30
noncomputable def c1399tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30c03c30fff030030cc0c3cfc03ff03f3c033f0ccfc33ff0
noncomputable def c1399tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1399tlll c1399tllr
noncomputable def c1399tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f01cfc043301ccc04f3010f0073c010c00730013c004fc01
noncomputable def c1399tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc1cc03433c1ccf043fc1033043cc10030430c1cc3073cc1
noncomputable def c1399tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65281) c1399tlrl c1399tlrr
noncomputable def c1399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c1399tll c1399tlr
noncomputable def c1399trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cd03f3403cd30f3433cd03334cccdccc373f0dcc3373ccd
noncomputable def c1399trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf32303c8c332f0cc8cf32f00c8cc320ff373fcd300cbcc32
noncomputable def c1399trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1399trll c1399trlr
noncomputable def c1399trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3e00cf8003e300f80c3ef0fc8cff2333cbccf230fcbcff2
noncomputable def c1399trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33cf0cc3033cc0cc0c33333f8c3fe03cf8cf3e303f8cffe
noncomputable def c1399trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c1399trrl c1399trrr
noncomputable def c1399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1399trl c1399trr
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211981) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c1399t⟩
theorem c1399tlll_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tlll.values = true := by
  decide +kernel
theorem c1399tllr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tllr.values = true := by
  decide +kernel
theorem c1399tll_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1399tlll c1399tllr (by decide +kernel) c1399tlll_closed c1399tllr_closed
theorem c1399tlrl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tlrl.values = true := by
  decide +kernel
theorem c1399tlrr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tlrr.values = true := by
  decide +kernel
theorem c1399tlr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65281) c1399tlrl c1399tlrr (by decide +kernel) c1399tlrl_closed c1399tlrr_closed
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c1399tll c1399tlr (by decide +kernel) c1399tll_closed c1399tlr_closed
theorem c1399trll_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trll.values = true := by
  decide +kernel
theorem c1399trlr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trlr.values = true := by
  decide +kernel
theorem c1399trl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1399trll c1399trlr (by decide +kernel) c1399trll_closed c1399trlr_closed
theorem c1399trrl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trrl.values = true := by
  decide +kernel
theorem c1399trrr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trrr.values = true := by
  decide +kernel
theorem c1399trr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c1399trrl c1399trrr (by decide +kernel) c1399trrl_closed c1399trrr_closed
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1399trl c1399trr (by decide +kernel) c1399trl_closed c1399trr_closed
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211981) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 937009397
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0400c103304c00c000c00f300c3c03001
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cc30333c0cc0f3e00f34c032000f8c0fe
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 5 3 2 0x3f3c3300), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 1065009397
noncomputable def c1401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330c3fc000cc0300f0c3c333000c03303cc0cf0
noncomputable def c1401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c343c1cf04fc103070c1c330c013c04cc1
noncomputable def c1401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1401tll c1401tlr
noncomputable def c1401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb332c3cb3f2cf34fcdc334ccd0f37032
noncomputable def c1401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc3330ffb3feccf80fec3f8033
noncomputable def c1401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1401trl c1401trr
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1401t⟩
theorem c1401tll_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tll.values = true := by
  decide +kernel
theorem c1401tlr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tlr.values = true := by
  decide +kernel
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1401tll c1401tlr (by decide +kernel) c1401tll_closed c1401tlr_closed
theorem c1401trl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trl.values = true := by
  decide +kernel
theorem c1401trr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trr.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1401trl c1401trr (by decide +kernel) c1401trl_closed c1401trr_closed
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 1129009397
noncomputable def c1402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3fc000cc030f3000c0330ccc0cf0
noncomputable def c1402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34fc130370c13004f010304cc1
noncomputable def c1402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1402tll c1402tlr
noncomputable def c1402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3cb3cdc334ccd0f34fcd
noncomputable def c1402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cf0fec0f833eccfb3fe
noncomputable def c1402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1402trl c1402trr
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1402t⟩
theorem c1402tll_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tll.values = true := by
  decide +kernel
theorem c1402tlr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tlr.values = true := by
  decide +kernel
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1402tll c1402tlr (by decide +kernel) c1402tll_closed c1402tlr_closed
theorem c1402trl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402trl.values = true := by
  decide +kernel
theorem c1402trr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402trr.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1402trl c1402trr (by decide +kernel) c1402trl_closed c1402trr_closed
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 1193009397
noncomputable def c1403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3330c3fc000cc030cf00fc333000c03303cc33f0
noncomputable def c1403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cdcf04fc130370c13304f01cf30c0103043c1
noncomputable def c1403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1403tll c1403tlr
noncomputable def c1403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ec3c8cf2cfcb032cccb3cd33343cd3f340f2
noncomputable def c1403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf03330cc3330ffb3feccf80fec3f8033
noncomputable def c1403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1403trl c1403trr
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1403t⟩
theorem c1403tll_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tll.values = true := by
  decide +kernel
theorem c1403tlr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tlr.values = true := by
  decide +kernel
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1403tll c1403tlr (by decide +kernel) c1403tll_closed c1403tlr_closed
theorem c1403trl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403trl.values = true := by
  decide +kernel
theorem c1403trr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403trr.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1403trl c1403trr (by decide +kernel) c1403trl_closed c1403trr_closed
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 105009497
noncomputable def c1404tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b92a6d9ae0044d9b66b84b9366a9ae1c970012aa4011366a9ae0044a9b66b8000166d9a400001db66900000a6d9a40044800769000000000601d580000180ae12001da408970012aa4
noncomputable def c1404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x236cdb25225cdb36c94897354db25757003b6c94002354db25725cd536c9400036cd2014b920002476b8480002014baa76d9b8004480002010000000c80400200edb25
noncomputable def c1404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298382153400) c1404tll c1404tlr
noncomputable def c1404trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x80001239d5c000048e22480000e08044b6cd7594b92db35d6709200003820112d535d6404480ed7594b9203b5d6489736cd5554b92db35ca52ea8003c41725cdb355552e4b54d759
noncomputable def c1404trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1c9759b64b64baa000212c00259b64b6225ca6d92d9c9729b64b6225d66d92d88971db64b6725c76d92d9c9759aa4b6725c001d2d889759aa4b6000876d92d800229b64b6
noncomputable def c1404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590289597622) c1404trl c1404trr
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964736568101) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x59b6536c76d9b66b54d01db66a80038000), (unpackWindows 9 3 5 0x3ab84baae4b889757094b9202240020000), c1404t⟩
theorem c1404tll_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tll.values = true := by
  decide +kernel
theorem c1404tlr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tlr.values = true := by
  decide +kernel
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298382153400) c1404tll c1404tlr (by decide +kernel) c1404tll_closed c1404tlr_closed
theorem c1404trl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trl.values = true := by
  decide +kernel
theorem c1404trr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trr.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590289597622) c1404trl c1404trr (by decide +kernel) c1404trl_closed c1404trr_closed
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964736568101) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 297009497
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x200edb2d0000000c80400036cd2015b9600024748b70012aac000000006000458007690000076d9a400458000201
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16ea800084b8210000100eb0400004037560000100c0021db65b622c80000e08002000058e22dc001d6d90840000403
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657236825) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6c03b40038000), (unpackWindows 9 3 5 0x2dd5756045b8045d608821084200020000), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657236825) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 745009497
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4680002010000000c8048d90016cb493ea01f1eb2afa807c7ac236401f1f92afa800058c011a001e24259a800018000000000602ab4800018093ea00016300001e3a890
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b278003af37d5e000ebcdf5580004832364001db180021e3a6c66cb20002b6c04680f196923480000e0800200f1d356c9a0002c75f558003e256cb2000f954002000068e
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74781185) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1e3a01e2001c0018000), (unpackWindows 10 3 5 0x1b2cd5f593ea46c9f57b64f011afaac0020000), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74781185) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 937009497
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x200edb2d0000000c80400036cd2015b9600024748b70012aac000000006000458007690000076d9a400458000201
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16ea80008cb8a52000120eb1480004837562000120c0021db65b622c80000e08002000058e22dc001d6d92948000483
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657236825) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b6c03b40038000), (unpackWindows 9 3 5 0x2dd5756245b8045d6298a5294a40020000), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657236825) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 105009597
noncomputable def c1408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3fc003cc0f0f3000c0330ccc0cf0
noncomputable def c1408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34fc130370c13004f010304cc1
noncomputable def c1408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1408tll c1408tlr
noncomputable def c1408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3cb3cdc334ccd0f34fcd
noncomputable def c1408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f0fec0f833eccfb3fe
noncomputable def c1408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1408trl c1408trr
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1408t⟩
theorem c1408tll_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tll.values = true := by
  decide +kernel
theorem c1408tlr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tlr.values = true := by
  decide +kernel
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1408tll c1408tlr (by decide +kernel) c1408tll_closed c1408tlr_closed
theorem c1408trl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408trl.values = true := by
  decide +kernel
theorem c1408trr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408trr.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1408trl c1408trr (by decide +kernel) c1408trl_closed c1408trr_closed
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 169009597
noncomputable def c1409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0cf03fc003c0cc333000c303030c0f30
noncomputable def c1409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034fc1003700d03070c1ccf0c013c04cc1
noncomputable def c1409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1409tll c1409tlr
noncomputable def c1409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccb3cd3f37032c334ccdcc34f0d03343cd
noncomputable def c1409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f3fe030f0c30cfb33ecfc803ec0fb0fe
noncomputable def c1409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1409trl c1409trr
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1409t⟩
theorem c1409tll_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tll.values = true := by
  decide +kernel
theorem c1409tlr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tlr.values = true := by
  decide +kernel
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1409tll c1409tlr (by decide +kernel) c1409tll_closed c1409tlr_closed
theorem c1409trl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trl.values = true := by
  decide +kernel
theorem c1409trr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trr.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1409trl c1409trr (by decide +kernel) c1409trl_closed c1409trr_closed
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 233009597
noncomputable def c1410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3fc003cc0f0f3000c0330ccc0cf0
noncomputable def c1410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34fc130370c13004f010304cc1
noncomputable def c1410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1410tll c1410tlr
noncomputable def c1410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3cb3cdc334ccd0f34fcd
noncomputable def c1410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f0fec0f833eccfb3fe
noncomputable def c1410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1410trl c1410trr
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1410t⟩
theorem c1410tll_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tll.values = true := by
  decide +kernel
theorem c1410tlr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tlr.values = true := by
  decide +kernel
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1410tll c1410tlr (by decide +kernel) c1410tll_closed c1410tlr_closed
theorem c1410trl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trl.values = true := by
  decide +kernel
theorem c1410trr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trr.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1410trl c1410trr (by decide +kernel) c1410trl_closed c1410trr_closed
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 425009597
noncomputable def c1411tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3fc003cc0f0f3000c0330ccc0cf0
noncomputable def c1411tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34fc130370c13004f010304cc1
noncomputable def c1411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1411tll c1411tlr
noncomputable def c1411trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3cb3cdc334ccd0f34fcd
noncomputable def c1411trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f0fec0f833eccfb3fe
noncomputable def c1411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1411trl c1411trr
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1411t⟩
theorem c1411tll_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tll.values = true := by
  decide +kernel
theorem c1411tlr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tlr.values = true := by
  decide +kernel
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1411tll c1411tlr (by decide +kernel) c1411tll_closed c1411tlr_closed
theorem c1411trl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411trl.values = true := by
  decide +kernel
theorem c1411trr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411trr.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1411trl c1411trr (by decide +kernel) c1411trl_closed c1411trr_closed
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 489009597
noncomputable def c1412tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf303c0fc33f03fc33303cc0c3000c30300cc0cf0
noncomputable def c1412tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f04c0d33043c1cf04f010304301ccf0c01cc070c1
noncomputable def c1412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1412tll c1412tlr
noncomputable def c1412trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f23f37032ccc8ccd0f340cdcc34f0dc3373cd
noncomputable def c1412trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30ccc30ffb3fe030f33e03fb03ecfc803e0cfb0fe
noncomputable def c1412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1412trl c1412trr
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1412t⟩
theorem c1412tll_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tll.values = true := by
  decide +kernel
theorem c1412tlr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tlr.values = true := by
  decide +kernel
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1412tll c1412tlr (by decide +kernel) c1412tll_closed c1412tlr_closed
theorem c1412trl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412trl.values = true := by
  decide +kernel
theorem c1412trr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412trr.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1412trl c1412trr (by decide +kernel) c1412trl_closed c1412trr_closed
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 553009597
noncomputable def c1413tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333c3fc003cc0f00f0c3c333000c03303cc0cf0
noncomputable def c1413tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cdcf04fc130370c13304f01c3f0c0103043c1
noncomputable def c1413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1413tll c1413tlr
noncomputable def c1413trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e3ccb0f2cfcb0320ccb3cd33343cd3f37332
noncomputable def c1413trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c1413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1413trl c1413trr
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1413t⟩
theorem c1413tll_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tll.values = true := by
  decide +kernel
theorem c1413tlr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tlr.values = true := by
  decide +kernel
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1413tll c1413tlr (by decide +kernel) c1413tll_closed c1413tlr_closed
theorem c1413trl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413trl.values = true := by
  decide +kernel
theorem c1413trr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413trr.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1413trl c1413trr (by decide +kernel) c1413trl_closed c1413trr_closed
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 1065009597
noncomputable def c1414tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333c3fc003cc0f0cf00fc333000c03303cc33f0
noncomputable def c1414tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c343c1cf04fc103070c1cff0c013c04cc1
noncomputable def c1414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1414tll c1414tlr
noncomputable def c1414trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb332c3cb3f2cf34fcdc334ccd0f37032
noncomputable def c1414trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3feccf80fec3f80f3
noncomputable def c1414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1414trl c1414trr
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1414t⟩
theorem c1414tll_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tll.values = true := by
  decide +kernel
theorem c1414tlr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tlr.values = true := by
  decide +kernel
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1414tll c1414tlr (by decide +kernel) c1414tll_closed c1414tlr_closed
theorem c1414trl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414trl.values = true := by
  decide +kernel
theorem c1414trr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414trr.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1414trl c1414trr (by decide +kernel) c1414trl_closed c1414trr_closed
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 1129009597
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033c3cc0cf000c0330ccc0ff0
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0dcf04fc13034cc13c040c1c3043c1
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb332c3cb3f2cf34fcdc334ccd0f37032
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cff80f3c3cf0fe0cfb33e03f83fe
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 1193009597
noncomputable def c1416tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333c3fc003cc0f0cf00fc333000c03303cc33f0
noncomputable def c1416tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cdcf04fc130370c13304f01cff0c0103043c1
noncomputable def c1416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1416tll c1416tlr
noncomputable def c1416trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e0fcb3f23fcb032cccb3cd33343cd3f370f2
noncomputable def c1416trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3feccf80fec3f80f3
noncomputable def c1416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1416trl c1416trr
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1416t⟩
theorem c1416tll_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tll.values = true := by
  decide +kernel
theorem c1416tlr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tlr.values = true := by
  decide +kernel
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1416tll c1416tlr (by decide +kernel) c1416tll_closed c1416tlr_closed
theorem c1416trl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416trl.values = true := by
  decide +kernel
theorem c1416trr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416trr.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1416trl c1416trr (by decide +kernel) c1416trl_closed c1416trr_closed
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 41025217
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3400c100f04300d0ffc03001000c030f0033c03f01
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe000f80c3e003f8c3f203f34c03203cc8cff2
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 7785033217
noncomputable def c1418tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc013c043f0cfc0ff003c30f000c303030c0cf0
noncomputable def c1418tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f0d03370cdcf04fc1c304cc10f04c0d
noncomputable def c1418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1418tll c1418tlr
noncomputable def c1418trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf803ec0f833ecccb0f2cf34fcdc0cb3f2
noncomputable def c1418trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30f0c0f303c3f83fecff8f03
noncomputable def c1418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1418trl c1418trr
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1418t⟩
theorem c1418tll_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tll.values = true := by
  decide +kernel
theorem c1418tlr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tlr.values = true := by
  decide +kernel
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1418tll c1418tlr (by decide +kernel) c1418tll_closed c1418tlr_closed
theorem c1418trl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418trl.values = true := by
  decide +kernel
theorem c1418trr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418trr.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1418trl c1418trr (by decide +kernel) c1418trl_closed c1418trr_closed
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 10345033217
noncomputable def c1419tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c010cc040ff00ffc030010f3c003f0000c000f00c3c033f0
noncomputable def c1419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd0cf343f0d0c3343ccd0c0343c0d0030403c103f04330d
noncomputable def c1419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1419tll c1419tlr
noncomputable def c1419trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f233fc8cf32303c8ccf2030c8cc320ff340032300c8c332
noncomputable def c1419trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c000f0303c030f00ff80ffe030f800fe033f80f03
noncomputable def c1419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1419trl c1419trr
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1419t⟩
theorem c1419tll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tll.values = true := by
  decide +kernel
theorem c1419tlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlr.values = true := by
  decide +kernel
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1419tll c1419tlr (by decide +kernel) c1419tll_closed c1419tlr_closed
theorem c1419trl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trl.values = true := by
  decide +kernel
theorem c1419trr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trr.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1419trl c1419trr (by decide +kernel) c1419trl_closed c1419trr_closed
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 20585033217
noncomputable def c1420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ff03004f0133c03f000c00f0c3c33f0
noncomputable def c1420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3c34ccd0f34fc133043c1cf04c0d
noncomputable def c1420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1420tll c1420tlr
noncomputable def c1420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0f833eccfb3f2c0cb332c3c803e
noncomputable def c1420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3030ffb3fe0c0cf03
noncomputable def c1420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1420trl c1420trr
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1420t⟩
theorem c1420tll_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tll.values = true := by
  decide +kernel
theorem c1420tlr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tlr.values = true := by
  decide +kernel
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1420tll c1420tlr (by decide +kernel) c1420tll_closed c1420tlr_closed
theorem c1420trl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trl.values = true := by
  decide +kernel
theorem c1420trr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trr.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1420trl c1420trr (by decide +kernel) c1420trl_closed c1420trr_closed
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 23145033217
noncomputable def c1421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f00ff80f03033c803cd300c8003e0c33400c103f0403f0000c030f00c0043ccd
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1421t⟩
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  decide +kernel
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 7849033217
noncomputable def c1422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c133c0ff000c303030c0c01
noncomputable def c1422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc334ccd0f34f0dcf04fc130340cd
noncomputable def c1422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1422tll c1422tlr
noncomputable def c1422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0f833eccfb3f2c0cb332c3c803e
noncomputable def c1422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f003f00f0c3f3030ffb3fe0c0cf03
noncomputable def c1422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1422trl c1422trr
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1422t⟩
theorem c1422tll_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tll.values = true := by
  decide +kernel
theorem c1422tlr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tlr.values = true := by
  decide +kernel
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1422tll c1422tlr (by decide +kernel) c1422tll_closed c1422tlr_closed
theorem c1422trl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422trl.values = true := by
  decide +kernel
theorem c1422trr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422trr.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1422trl c1422trr (by decide +kernel) c1422trl_closed c1422trr_closed
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 10409033217
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c000f000f80032300c800fe0c03400c100f0430f0000c000f00c00403cd
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 20649033217
noncomputable def c1424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f010304cf000c00f0c3c0ff0
noncomputable def c1424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf34c0d0f073c13f04f0d
noncomputable def c1424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1424tll c1424tlr
noncomputable def c1424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe0cfb33e03f803ecccb0f2cfcb03e
noncomputable def c1424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfcf03cff8303cc0c03f
noncomputable def c1424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1424trl c1424trr
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1424t⟩
theorem c1424tll_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tll.values = true := by
  decide +kernel
theorem c1424tlr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tlr.values = true := by
  decide +kernel
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1424tll c1424tlr (by decide +kernel) c1424tll_closed c1424tlr_closed
theorem c1424trl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424trl.values = true := by
  decide +kernel
theorem c1424trr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424trr.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1424trl c1424trr (by decide +kernel) c1424trl_closed c1424trr_closed
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 23209033217
noncomputable def c1425tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f010030430010f004330100fc033f0000c030f00f3c03ff0
noncomputable def c1425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f343ccd00f3433cd0cc343f0d03f04300d0f03430cd
noncomputable def c1425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1425tll c1425tlr
noncomputable def c1425trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc80cf2333c8c3f233cc800f2300c8cc3230cc8c0f2
noncomputable def c1425trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc003f030fc033f00ff80ffe030f800fe033f80f03
noncomputable def c1425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1425trl c1425trr
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1425t⟩
theorem c1425tll_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tll.values = true := by
  decide +kernel
theorem c1425tlr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tlr.values = true := by
  decide +kernel
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1425tll c1425tlr (by decide +kernel) c1425tll_closed c1425tlr_closed
theorem c1425trl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425trl.values = true := by
  decide +kernel
theorem c1425trr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425trr.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1425trl c1425trr (by decide +kernel) c1425trl_closed c1425trr_closed
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 7913033217
noncomputable def c1426tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304ff03004f0133c03f000c303030c33f0
noncomputable def c1426tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370cd33343cd3034f0d0f073c13f040cd
noncomputable def c1426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1426tll c1426tlr
noncomputable def c1426trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf803ec0f833ec3c83f2c0cb33203cb3f2
noncomputable def c1426trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30f0c0f303c3f83fecff8f03
noncomputable def c1426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1426trl c1426trr
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1426t⟩
theorem c1426tll_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tll.values = true := by
  decide +kernel
theorem c1426tlr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tlr.values = true := by
  decide +kernel
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1426tll c1426tlr (by decide +kernel) c1426tll_closed c1426tlr_closed
theorem c1426trl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426trl.values = true := by
  decide +kernel
theorem c1426trr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426trr.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1426trl c1426trr (by decide +kernel) c1426trl_closed c1426trr_closed
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 10473033217
noncomputable def c1427tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33010fc043ff00c0043c010f3c033f0000c000f00c3c00ff0
noncomputable def c1427tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd03f3430cd0f33403cd0f034330d00f040fc10c0343f0d
noncomputable def c1427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1427tll c1427tlr
noncomputable def c1427trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f203fc8c0f2333c803f2330c8c332000c8c032030c8cf32
noncomputable def c1427trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c0f030003c0c0f033f803fe000f80c3e003f80ffe
noncomputable def c1427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1427trl c1427trr
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1427t⟩
theorem c1427tll_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tll.values = true := by
  decide +kernel
theorem c1427tlr_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tlr.values = true := by
  decide +kernel
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1427tll c1427tlr (by decide +kernel) c1427tll_closed c1427tlr_closed
theorem c1427trl_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427trl.values = true := by
  decide +kernel
theorem c1427trr_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427trr.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1427trl c1427trr (by decide +kernel) c1427trl_closed c1427trr_closed
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 20713033217
noncomputable def c1428tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ff03004f0133c03f000c00f0c3c33f0
noncomputable def c1428tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cd3f04c0d33043c1cf04f0d
noncomputable def c1428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1428tll c1428tlr
noncomputable def c1428trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33e0fcb3f2ccc80f2c3c803e
noncomputable def c1428trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3030ffb3fe0c0cf03
noncomputable def c1428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1428trl c1428trr
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1428t⟩
theorem c1428tll_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tll.values = true := by
  decide +kernel
theorem c1428tlr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tlr.values = true := by
  decide +kernel
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1428tll c1428tlr (by decide +kernel) c1428tll_closed c1428tlr_closed
theorem c1428trl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428trl.values = true := by
  decide +kernel
theorem c1428trr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428trr.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1428trl c1428trr (by decide +kernel) c1428trl_closed c1428trr_closed
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 23273033217
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd0cf340fc10c3343ccd03fc03001000c030f000fc000c1
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0ffe03c0c033f03fc8003e300c80cf200fc803fe
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 7977033217
noncomputable def c1430tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304ff03004f010cc333000c303030c0cf0
noncomputable def c1430tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83cdcf34fcd03370cd3f04c0d3c34ccd
noncomputable def c1430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1430tll c1430tlr
noncomputable def c1430trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0f0fecff8303c0f833ec3cb3f200fb33e
noncomputable def c1430trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c30fcc3c0cfcf0c00f030f0c30f0f00f
noncomputable def c1430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1430trl c1430trr
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1430t⟩
theorem c1430tll_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tll.values = true := by
  decide +kernel
theorem c1430tlr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tlr.values = true := by
  decide +kernel
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1430tll c1430tlr (by decide +kernel) c1430tll_closed c1430tlr_closed
theorem c1430trl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430trl.values = true := by
  decide +kernel
theorem c1430trr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430trr.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1430trl c1430trr (by decide +kernel) c1430trl_closed c1430trr_closed
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 10537033217
noncomputable def c1431tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc043ff00c0043c01033c03cf0000c000f00c3c033f0
noncomputable def c1431tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c803cd03f3400320f034330d0030403c10c0343f0d
noncomputable def c1431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1431tll c1431tlr
noncomputable def c1431trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f8c3f233fc8003e33cc8c0f200cc8c33203cc8ccf2
noncomputable def c1431trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c00cf0333c03cf03f0c000f033f80f0300f0c0c0f
noncomputable def c1431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1431trl c1431trr
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1431t⟩
theorem c1431tll_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tll.values = true := by
  decide +kernel
theorem c1431tlr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tlr.values = true := by
  decide +kernel
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1431tll c1431tlr (by decide +kernel) c1431tll_closed c1431tlr_closed
theorem c1431trl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431trl.values = true := by
  decide +kernel
theorem c1431trr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431trr.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1431trl c1431trr (by decide +kernel) c1431trl_closed c1431trr_closed
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 20777033217
noncomputable def c1432tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304ff03004f0133c03f000c00f0c3c33f0
noncomputable def c1432tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc83cdcf34fcd3034f0d0f073c13f04ccd
noncomputable def c1432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1432tll c1432tlr
noncomputable def c1432trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0f0fe0ffb3fe0cfb33ecfc803ec0f80fe
noncomputable def c1432trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc33fccfc0ffcf0c03f030f0c30f0f03f
noncomputable def c1432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1432trl c1432trr
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1432t⟩
theorem c1432tll_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tll.values = true := by
  decide +kernel
theorem c1432tlr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tlr.values = true := by
  decide +kernel
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1432tll c1432tlr (by decide +kernel) c1432tll_closed c1432tlr_closed
theorem c1432trl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432trl.values = true := by
  decide +kernel
theorem c1432trr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432trr.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1432trl c1432trr (by decide +kernel) c1432trl_closed c1432trr_closed
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 23337033217
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c80cf20cf343ccd00f343fcd03f0430010030403f0000c030f003fc030cd
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffc00ff00cfc0f3f033fc0f0300f0c03fe03fc8003e03ff80fc3
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 425033217
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10c0043c010fc043cf0000c00c300c3c03ff0
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0333fc8003e030f8cf3203f34c032330c8c3f2
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 8169033217
noncomputable def c1435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c040c1000700130070f033c0c3000c303003c0ff0
noncomputable def c1435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd3c340cdc33400dc0373c133043c13f04c0d
noncomputable def c1435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1435tll c1435tlr
noncomputable def c1435trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf80fe00fb03e0cfb332c3cb0323f340320ccb3f2
noncomputable def c1435trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f3c0c00fc03cc030c0c0030ffb3fec00f303
noncomputable def c1435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1435trl c1435trr
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1435t⟩
theorem c1435tll_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tll.values = true := by
  decide +kernel
theorem c1435tlr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tlr.values = true := by
  decide +kernel
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1435tll c1435tlr (by decide +kernel) c1435tll_closed c1435tlr_closed
theorem c1435trl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435trl.values = true := by
  decide +kernel
theorem c1435trr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435trr.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1435trl c1435trr (by decide +kernel) c1435trl_closed c1435trr_closed
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 10729033217
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0d0c0343c0d003043c010fc0403c10c0043cf00ffc030f0000c000f0033c00c01
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03c0c000f003f8003e030f80cfe30fc80f3233cc8c03203f340032330c8cff2
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 20969033217
noncomputable def c1437tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070013004f0133c0ff000c00f0c3c0001
noncomputable def c1437tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34f0d33343cd003700d0f073c13f04c0d
noncomputable def c1437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1437tll c1437tlr
noncomputable def c1437trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3fb03e0cfb33ec3cb3f2c0c8332ccc803e
noncomputable def c1437trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfcf0300ff03f300c303cff8003c00f303
noncomputable def c1437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1437trl c1437trr
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1437t⟩
theorem c1437tll_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tll.values = true := by
  decide +kernel
theorem c1437tlr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tlr.values = true := by
  decide +kernel
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1437tll c1437tlr (by decide +kernel) c1437tll_closed c1437tlr_closed
theorem c1437trl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437trl.values = true := by
  decide +kernel
theorem c1437trr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437trr.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1437trl c1437trr (by decide +kernel) c1437trl_closed c1437trr_closed
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 23529033217
noncomputable def c1438tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc043f010c0040c010f00403f00cfc00cf0000c030f00f3c03ff0
noncomputable def c1438tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd03f3430cd0f33403cd0f034330d00f040fc10c0343f0d
noncomputable def c1438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1438tll c1438tlr
noncomputable def c1438trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf230fc800f2303c80cf230cc80f32300c8cc3200cc8cf32
noncomputable def c1438trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0f03000fc0c3f033f803fe000f80c3e003f80ffe
noncomputable def c1438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1438trl c1438trr
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1438t⟩
theorem c1438tll_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tll.values = true := by
  decide +kernel
theorem c1438tlr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlr.values = true := by
  decide +kernel
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1438tll c1438tlr (by decide +kernel) c1438tll_closed c1438tlr_closed
theorem c1438trl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trl.values = true := by
  decide +kernel
theorem c1438trr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trr.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1438trl c1438trr (by decide +kernel) c1438trl_closed c1438trr_closed
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 1833033217
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x44aecea35000803aec9404e2e6bb250000e68c80400000032010000e38c804044aecea1d271335cd7a004c2ece8d0271275cd7a000059cd1800000000060000059c71800112001d6400448000201
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9675309c0024d76773e274b9ae76804e2ece4c6e27403ae7680001d7671300096735238002000048e0009671d2388920000382271335db4e400259d1e610000bb38e080002ece692
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671253753145) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x135d8ebb4d733ae6bb3ace6ae6b01d7671c0038000), (unpackWindows 5 3 5 0x9c271202240020000), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671253753145) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 3113033217
noncomputable def c1440tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7692000247400030e3201b39200024740448000201d6ac75c56e004b2e995b80000000c8049ab1d715b876ac001d6e35ab00075b8b3ac001d6e000000001800001461c600044800759026ac001d6e1dab1d715b8
noncomputable def c1440tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x134b8af565dad00ebd59d6b403af566ced00ebd59d59c03af56404d00ebd5926b403af56404b2e8c749d6ac0001d275ab00eb749b3ac0001d24044ae8c91d000803ae8975a480eb94576ac0001d249ab1d74749
noncomputable def c1440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3686289901853) c1440tll c1440tlr
noncomputable def c1440trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd6b4001d2b89ad00074ae76b4001d2bb56700074ae00080001238002518748eb3b4001d2bb567000038222480000e09d67000038200094caf5649ad2e2bd5976b4b8af5675ad2e2bd59269275d25940002e8c382
noncomputable def c1440trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x134ba4ac9f5ad1d72b270009464ac9c9ad1d72b2776b4004ac9f5ad0012b2776b475cac9eced0012b27000075d184f5670012b27259c75d32c9dad1d714aed6b475c52b804d2e994aed59c03ae3489ad0012b27
noncomputable def c1440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 664945497262) c1440trl c1440trr
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087324593497) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5d3275d0eb8ae8c01d7461c0038000), (unpackWindows 14 3 5 0x35ad3b5a26b5676804d6b5676ac4d5aceb0096d59c02240020000), c1440t⟩
theorem c1440tll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tll.values = true := by
  decide +kernel
theorem c1440tlr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlr.values = true := by
  decide +kernel
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3686289901853) c1440tll c1440tlr (by decide +kernel) c1440tll_closed c1440tlr_closed
theorem c1440trl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trl.values = true := by
  decide +kernel
theorem c1440trr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trr.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 664945497262) c1440trl c1440trr (by decide +kernel) c1440trl_closed c1440trr_closed
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087324593497) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 4393033217
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0f0343f0d00f043f0100304300d0c0043cf00ffc030f0000c000f0033c03c01
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03c0c000f003f8003e030f80cfe30fc80f3233cc80c32000c8c032330c8cff2
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 5673033217
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0fc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03c0c000f0000c00fe033f80c03000f8c3f233fc8cc32300c80c3233cc80c3e
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 8233033217
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c0cfe030f800fe03c0cc3f233fc8cc32300c80c3233cc8003e
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
