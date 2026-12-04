import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2690M : Machine 4 := unpackMachine4 20481917287
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4f0cc3f330fcc000000f0003c30003c0
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc33f003fc33f20c0f4333d0c0cbc03f
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 20481917327
noncomputable def c2691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0cf3003c00003c00fc03fc0
noncomputable def c2691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3233c8ff230f4f3dff300310cc4c32
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2691t⟩
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tl.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tr.values = true := by
  decide +kernel
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 20481917347
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccff03c0cfc33cc00003c00fc003c0
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cc8cf23fc8f3d00c433130f4c32
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 20485117367
noncomputable def c2693tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x673600006548000a900055d4400329000d5d4401736000025482e72900000308ce729000003180000000000100000a9000001000000000ab11000000e01ab1530
noncomputable def c2693tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x673900006aa500000156222810000500002aa50173900006aa5000b60005556800336000d556806729000069540000501ab16640001901ab16640000000002281
noncomputable def c2693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25464861108564) c2693tll c2693tlr
noncomputable def c2693trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x500abab26000003562c716000b900052b2600339000d2b260001901aaacd9000050000048a000b90004acd900339000cacd90000500aaacd90000500ab148a
noncomputable def c2693trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x339000d58e7000003562c7660000000055897000b9000d58e7000b9000554aa01739000024aa06739000064aa0001901ab14aa00339000d54aa
noncomputable def c2693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 107402210086) c2693trl c2693trr
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 895659193) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0xd50005501ab100ab1000060000200000), (unpackWindows 7 4 5 0x67390173900339000b9000190000500000), c2693t⟩
theorem c2693tll_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693tll.values = true := by
  decide +kernel
theorem c2693tlr_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693tlr.values = true := by
  decide +kernel
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25464861108564) c2693tll c2693tlr (by decide +kernel) c2693tll_closed c2693tlr_closed
theorem c2693trl_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693trl.values = true := by
  decide +kernel
theorem c2693trr_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693trr.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 107402210086) c2693trl c2693trr (by decide +kernel) c2693trl_closed c2693trr_closed
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 3) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 895659193) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 20510717367
noncomputable def c2694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33fc0f033f0c0303cc00003c00fc003c0
noncomputable def c2694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fcff23038f0e30c8f320cc4c3d3cf4cf2
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2694t⟩
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tl.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tr.values = true := by
  decide +kernel
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 20517117367
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33cccf3003c00003c00fc03fc0
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff230f8f3e30c8f320cc4c3d3cf4cf2
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 20520317367
noncomputable def c2696tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x44d940002559456df09584d397cd9400025554d5c90000991d0000194c21405b3570000090900014000264b456cd0994dc5c15b7c256138d0014b0026624c00000265308000000000002005c91c00000800014b0000020015b44256138d0000000008501
noncomputable def c2696tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1b7cd002561976cd5c00994c9db44d002561976df340095961856cd000097660056d584e7df80000002653170056d584e7d18000509989b2e0056d94dc44d8000500000b0a0056c00993624d5c9000007020001426532c29b44d0026654e
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95455808900465) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x95840099002542653000080000), (unpackWindows 10 3 6 0x15b7c015b6cd5c56d16df3456cd6d134d5c9000140000), c2696t⟩
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tl.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tr.values = true := by
  decide +kernel
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95455808900465) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 20523517367
noncomputable def c2697tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa69eed50b55800284c6d56001a133355800684cad560000c22b558000318000000004000548000100000029bc4000548053e3c
noncomputable def c2697tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001228b5a80069ad6d6a001a6b735a80069ad00000008a040004de2281003269eed500d580d3e6c0656034f9b000280029a5
noncomputable def c2697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1772600148) c2697tll c2697tlr
noncomputable def c2697trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d6a001970800c9a7caae00013ddb2d8b5a80025c2036a0342ab819a80d0aae00013dd9a580028a7caa6016a0142ab80069a7caae
noncomputable def c2697trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x66a034f75c0000053797016a034f75c0da80d3dd7016a014d7c80da80d35f2001a69ed76800c9a7b5da00013ddb39819a80d35f2
noncomputable def c2697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3528986748354) c2697trl c2697trr
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 682030218) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x69ec069805314de00180010000), (unpackWindows 10 3 5 0xc8335cd6adad4b5a81b5016a00340028000), c2697t⟩
theorem c2697tll_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697tll.values = true := by
  decide +kernel
theorem c2697tlr_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697tlr.values = true := by
  decide +kernel
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1772600148) c2697tll c2697tlr (by decide +kernel) c2697tll_closed c2697tlr_closed
theorem c2697trl_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697trl.values = true := by
  decide +kernel
theorem c2697trr_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697trr.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3528986748354) c2697trl c2697trr (by decide +kernel) c2697trl_closed c2697trr_closed
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 682030218) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 20539517367
noncomputable def c2698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x313f33fcc3330f0cfc33ccc30303c0ff03f000003c00f303c0c
noncomputable def c2698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f80ff0cf803e30f8f3e0fc80f233c8c3230f4f3d3cc8ff2
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2698t⟩
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tl.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tr.values = true := by
  decide +kernel
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 20542717367
noncomputable def c2699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33cccf3003c00003c00fc03fc0
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff230f8f3e30c8f320cc4c3d3cf4cf2
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2699t⟩
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tl.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 20673917387
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff33ccc3f300cc3c33f0c3330c0c0f03fc00300000f003f00f303c0c
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0cfcf3f00fcff20c0cc3f33c8f3203c8f3d0cc4c3d30c83f2
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 20993917387
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc7cccff33f0cff03c0c03303c03303cc03c000003003c00fc00fc0
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f0c0ccf23fc80c30cc803230c833d00f4c3d3cf4f32
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 21313917387
noncomputable def c2702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0cfc300ccf3003c00003c00fc03fc0
noncomputable def c2702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fcff20cccc3f30c8f320cc4c3d3cf4cf2
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2702t⟩
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tl.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tr.values = true := by
  decide +kernel
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 21633917387
noncomputable def c2703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333fccfc33c0c3c300ccff03cc00f03f000003c000300c0c
noncomputable def c2703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc03f3fc833330fcf3203c8f3d0cc4c3d30c8cf2
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2703t⟩
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tl.values = true := by
  decide +kernel
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tr.values = true := by
  decide +kernel
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 20481917427
noncomputable def c2704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c2704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3fc80ff33fcc320cc4c3df0f4cf2
noncomputable def c2704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2704tl c2704tr
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2704t⟩
theorem c2704tl_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tl.values = true := by
  decide +kernel
theorem c2704tr_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tr.values = true := by
  decide +kernel
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2704tl c2704tr (by decide +kernel) c2704tl_closed c2704tr_closed
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 20481917447
noncomputable def c2705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7c31fff00310cc7cfc0ff03c00003c00f0f0ffc
noncomputable def c2705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3233cbffdf3f4ffd30c8ff2
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2705t⟩
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tl.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tr.values = true := by
  decide +kernel
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 20485117467
noncomputable def c2706tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x8f200265725c800995c000d532c505242455341495eb955000113420055a00018219240002000000000800524000200bcf0000802968000608
noncomputable def c2706tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x14009125c990024496172d99fd40000021404000d08501de346d9b209951b66c885cd7185f1fdd7ae3a47f7091a6d0b72d99fd4
noncomputable def c2706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 49180074364) c2706tll c2706tlr
noncomputable def c2706trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x255002691b7a4009a4600544d24295bc000f1aa6f0003c68526d9b595005000242b7a401af69a6f0025cf495401af697f7b66d63726400090a
noncomputable def c2706trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x37a425ebbf71f9b5c77e3c8246d67972091b59c95425ebbf7219b57318000244d1771f46dde6b78c25f2ae265097cab80166d5327
noncomputable def c2706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 778918990) c2706trl c2706trr
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 93348468541) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 6 0x9b546db6609709144d002000), (unpackWindows 18 2 6 0x7f79728f2a6f56fde9265de372171f85c2dcc9925500b149005000), c2706t⟩
theorem c2706tll_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tll.values = true := by
  decide +kernel
theorem c2706tlr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tlr.values = true := by
  decide +kernel
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 49180074364) c2706tll c2706tlr (by decide +kernel) c2706tll_closed c2706tlr_closed
theorem c2706trl_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706trl.values = true := by
  decide +kernel
theorem c2706trr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706trr.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 778918990) c2706trl c2706trr (by decide +kernel) c2706trl_closed c2706trr_closed
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 93348468541) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 20501117467
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d00c43313ff3cfc0ff3ffc3cf3c3c0cf03c00003c0030f3f3c
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffff3bcce3f380fff038ff2ffc8cf230cbc32f3c8cce
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 20510717467
noncomputable def c2708tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f3fc0f0f3f3c0303cc00003c00fc003c0
noncomputable def c2708tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbc3d3cf7f3d00c43310ff0ffcfff0c3d
noncomputable def c2708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2708tll c2708tlr
noncomputable def c2708trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33bc0e3c3bf0e3fcbff2fcc8cf2f3c8c0e
noncomputable def c2708trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccfff0fc33fff3803f30fcf3f
noncomputable def c2708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2708trl c2708trr
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2708t⟩
theorem c2708tll_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tll.values = true := by
  decide +kernel
theorem c2708tlr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tlr.values = true := by
  decide +kernel
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2708tll c2708tlr (by decide +kernel) c2708tll_closed c2708tlr_closed
theorem c2708trl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708trl.values = true := by
  decide +kernel
theorem c2708trr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708trr.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2708trl c2708trr (by decide +kernel) c2708trl_closed c2708trr_closed
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 20517117467
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310cc7cfc0ff03c00003c00f0f0ffc
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff80fff0f8cfef0c8cf23fcbcfe
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 20520317467
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f7cfd0cc4031f0c4c3d3ff3cfc0ff03c00003c00f0f3ffc
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffffe03ffcfff3fbc3e33f8cf230cbc323fc8ffe
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 20523517467
noncomputable def c2711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310cc7cfc0ff03c00003c00f0f0ffc
noncomputable def c2711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff80fff0f8cfef0c8cf23fcbcfe
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2711t⟩
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tl.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tr.values = true := by
  decide +kernel
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 20533117467
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4c3d3ff3ffc00c4cfcf3f03c00003c00f0f03fc
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffe03ffc3e33f8cf230cbc323fcbcfe
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 20539517467
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40313ff3ffc0cc4cfcf3f03c00003c00f0f03fc
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffe03ffc3e33f83f2f0c8cf23fcbcfe
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 20542717467
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d30c8331fff003130f7cfc0ff03c00003c00f0f0ffc
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffcfe3ffbc3e33c8ff233fbffe
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 20481917487
noncomputable def c2715t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03f003fc303d0c0c833f23c3f0003100000f00000f000f31
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2715t⟩
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715t.values = true := by
  decide +kernel
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 20481917527
noncomputable def c2716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccf23fc8c3d00c433130c8ffcf3f03fcf0f0000f0003c033f3ffc
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2716t⟩
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  decide +kernel
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 20481917547
noncomputable def c2717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff203fcc3233f4ffd33c8331fff0031f0f0000f0003c0f3f0c3d
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2717t⟩
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  decide +kernel
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 20485117567
noncomputable def c2718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcc3f3cfccff303c0003c000f03c3c
noncomputable def c2718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccce3f38cf20cc4c3d30c8ff2
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2718t⟩
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tl.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tr.values = true := by
  decide +kernel
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 20501117567
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cf3f033c30f3c3c3cf3cc00f003000003c00fc03fc0
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03fc0ce33c8ff23338c323cc8c3d00c43313cf40f2
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 20510717567
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3fc0f0f3f3c0303cc00003c00fc003c0
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03fcff23338fce30c8f320cc4c3d3cf4cf2
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 20517117567
noncomputable def c2721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33f8ffe33c8c3d30c8ff200c7cfcfff03c00003c00f0f0331
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2721t⟩
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  decide +kernel
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 20520317567
noncomputable def c2722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd0cc7ffc00c4c3d0ff0cfcf3f03c00003c00f0f0ffc
noncomputable def c2722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0ff8ffe33fc3f23fc8c323ff7ffd33c8cfe
noncomputable def c2722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2722tl c2722tr
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2722t⟩
theorem c2722tl_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tl.values = true := by
  decide +kernel
theorem c2722tr_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tr.values = true := by
  decide +kernel
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2722tl c2722tr (by decide +kernel) c2722tl_closed c2722tr_closed
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 20523517567
noncomputable def c2723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40313ff3ffc0cc4cfcf3f03c00003c00f0f03fc
noncomputable def c2723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffe03ffc3e33f83f2f0c8cf23fcbcfe
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2723t⟩
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tl.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tr.values = true := by
  decide +kernel
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 20526717567
noncomputable def c2724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4c3d3ff3ffc00c4cfcf3f03c00003c00f0f03fc
noncomputable def c2724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3fc3fe3ff8ff233c83f233fbc3f
noncomputable def c2724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2724tl c2724tr
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2724t⟩
theorem c2724tl_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tl.values = true := by
  decide +kernel
theorem c2724tr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tr.values = true := by
  decide +kernel
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2724tl c2724tr (by decide +kernel) c2724tl_closed c2724tr_closed
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 20533117567
noncomputable def c2725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f83fe3ff83f230f4c3233c8ff2
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2725t⟩
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tl.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tr.values = true := by
  decide +kernel
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 20539517567
noncomputable def c2726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f3f0ffcfff3c3c0003c000f00cfc
noncomputable def c2726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f83fe3ff83f230f4c3233c8ff2
noncomputable def c2726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2726tl c2726tr
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2726t⟩
theorem c2726tl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tl.values = true := by
  decide +kernel
theorem c2726tr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tr.values = true := by
  decide +kernel
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2726tl c2726tr (by decide +kernel) c2726tl_closed c2726tr_closed
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 20542717567
noncomputable def c2727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcff230c8cf233f8331fff0031f0f0000f0003c0f3f0c3d
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2727t⟩
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  decide +kernel
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 20993917587
noncomputable def c2728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0031f3f3c3cfcf03fc3f03cc00f03f000003c003303fc0
noncomputable def c2728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c33fc80c303fc3323cc8f3d30f433d30c8cf2
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2728t⟩
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tl.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tr.values = true := by
  decide +kernel
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 21633917587
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fc8ff230f4c3233c83f3
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 21765117227
noncomputable def c2730tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f1ccfc4c031f00c403f130033c00c0000300003c0000031
noncomputable def c2730tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fcf0cefc33800ff0c0cb3032fcfc4303dcc0f430ce
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2730t⟩
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tl.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tr.values = true := by
  decide +kernel
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 21765117247
noncomputable def c2731tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc733f1c0fc4c3f1f0fc40031c00c4c00c00000f000f003003f1
noncomputable def c2731tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0fffc33800ffc03fc30cecc33b303dfcfc4303d0c0c8f0ce
noncomputable def c2731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c2731tl c2731tr
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2731t⟩
theorem c2731tl_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731tl.values = true := by
  decide +kernel
theorem c2731tr_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731tr.values = true := by
  decide +kernel
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c2731tl c2731tr (by decide +kernel) c2731tl_closed c2731tr_closed
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 21765117367
noncomputable def c2732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3233380310003c00c0303f1
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2732t⟩
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  decide +kernel
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 21765117467
noncomputable def c2733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc433f1ccfc4f3f1f00f0003100000f000300f003f1
noncomputable def c2733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fffc33800ff303fc30cecc0f43032cc0c8f0ce
noncomputable def c2733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2733tl c2733tr
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2733t⟩
theorem c2733tl_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tl.values = true := by
  decide +kernel
theorem c2733tr_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tr.values = true := by
  decide +kernel
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2733tl c2733tr (by decide +kernel) c2733tl_closed c2733tr_closed
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 21765117547
noncomputable def c2734tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x5417665aca5a6579d905413665aca5a0939d9217176655c7da0939d91f6995e76485c002553298800060815000254f213400020000000008005240002007e2000182217136655c
noncomputable def c2734tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xa61095a5c5f859969718695e785a61a539e16915f5e785a5f842569710056657d069840093350050957d04014008f250003cb1404002b2c5017e10024cd457d39e169
noncomputable def c2734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 34049) c2734tll c2734tlr
noncomputable def c2734trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x566b40b857c00a256a61000346801400090a7e1000346801423d02e7e15d95e95f853657a5a614d95e9457c01a1890054d9adf4015766b7d86900686269857657a5
noncomputable def c2734trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x15f657661e1a595d98715f093661c00023cb1700066b2c5e1a424d9877e16577279f8424dc9ea61093727857d765a9615f4d96a5a1a5365a968695d96a5a98595dc9e
noncomputable def c2734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144485425750) c2734trl c2734trr
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178335082865) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 6 0x66b5d94d965709308f002000), (unpackWindows 6 2 6 0x869a617e115f005000), c2734t⟩
theorem c2734tll_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tll.values = true := by
  decide +kernel
theorem c2734tlr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tlr.values = true := by
  decide +kernel
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 34049) c2734tll c2734tlr (by decide +kernel) c2734tll_closed c2734tlr_closed
theorem c2734trl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734trl.values = true := by
  decide +kernel
theorem c2734trr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734trr.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144485425750) c2734trl c2734trr (by decide +kernel) c2734trl_closed c2734trr_closed
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178335082865) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 21765117567
noncomputable def c2735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce03fcc3d30c8cf2f0f00310003c00c0f03f1
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2735t⟩
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  decide +kernel
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 21896317207
noncomputable def c2736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc323338cc30fc703d0003c0000c4c3d
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2736t⟩
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  decide +kernel
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 21960317207
noncomputable def c2737tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4ff1ffc403dc0c43f10003c0000c73f1
noncomputable def c2737tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338c32003b00ecff4ffd03f70fd0ff7ffd
noncomputable def c2737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2737tll c2737tlr
noncomputable def c2737trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc30f0c0c3c30ccc3cf38fce333bcce0f3bfce
noncomputable def c2737trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3f0ffc303ffcff
noncomputable def c2737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c2737trl c2737trr
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2737t⟩
theorem c2737tll_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tll.values = true := by
  decide +kernel
theorem c2737tlr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tlr.values = true := by
  decide +kernel
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2737tll c2737tlr (by decide +kernel) c2737tll_closed c2737tlr_closed
theorem c2737trl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737trl.values = true := by
  decide +kernel
theorem c2737trr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737trr.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c2737trl c2737trr (by decide +kernel) c2737trl_closed c2737trr_closed
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 22024317207
noncomputable def c2738tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70310003c0000c4cf1
noncomputable def c2738tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff70fdc0f4c3df0f43fd
noncomputable def c2738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2738tll c2738tlr
noncomputable def c2738trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3f30c3c3cf0ffce333bcce3f38cc3
noncomputable def c2738trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0fc0ffc3ffcff
noncomputable def c2738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c2738trl c2738trr
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2738t⟩
theorem c2738tll_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tll.values = true := by
  decide +kernel
theorem c2738tlr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tlr.values = true := by
  decide +kernel
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2738tll c2738tlr (by decide +kernel) c2738tll_closed c2738tlr_closed
theorem c2738trl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738trl.values = true := by
  decide +kernel
theorem c2738trr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738trr.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c2738trl c2738trr (by decide +kernel) c2738trl_closed c2738trr_closed
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 22280317207
noncomputable def c2739tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c400f1c03c7003100000f000000c4c031
noncomputable def c2739tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7c03d0c0f733f1c0fc4c3f10cfc4c03d
noncomputable def c2739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2739tll c2739tlr
noncomputable def c2739trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc38c30e0cc38030ecc0c8300ecc03b030e
noncomputable def c2739trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc00ffc03ff30c3cc338f0ce0c30cf0c3
noncomputable def c2739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2739trl c2739trr
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c2739t⟩
theorem c2739tll_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tll.values = true := by
  decide +kernel
theorem c2739tlr_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tlr.values = true := by
  decide +kernel
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2739tll c2739tlr (by decide +kernel) c2739tll_closed c2739tlr_closed
theorem c2739trl_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739trl.values = true := by
  decide +kernel
theorem c2739trr_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739trr.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2739trl c2739trr (by decide +kernel) c2739trl_closed c2739trr_closed
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
