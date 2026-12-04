import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2560M : Machine 4 := unpackMachine4 15382695497
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf7ff1f0f7cf1fcc40f10fc7ffc0ff0ffc33f003003c00fcf3f3c31
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33fffcef338fce0f0bf3df3f7ffd3338c3f
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 15382703497
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf7f3d0fc7ff1f0f7f3103c43fc00c00fcf0c7cf1
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcfce30fcf3ffff43c2f3f43fd3ff4cce
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 15385767497
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf13cfc400f13c3c40cf1003f00cfc000c0033003cc0f031
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc3fce0c0fc333f03c3830ce0300803c200c3833ce
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 15580967497
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f00cfc30ce00f380f03003c430f1000c000fc3c0c403c2
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 2) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 15772967497
noncomputable def c2564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f10ffc43cf1003c430f10cfc4f0313f0c400fc000c00c30033f0ff31
noncomputable def c2564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f0c0fc3c3f00cfc0fce0ff383cce00f0830ce00f380f03
noncomputable def c2564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2564tl c2564tr
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c2564t⟩
theorem c2564tl_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tl.values = true := by
  decide +kernel
theorem c2564tr_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tr.values = true := by
  decide +kernel
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2564tl c2564tr (by decide +kernel) c2564tl_closed c2564tr_closed
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 15900967497
noncomputable def c2565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc43ff1033c43cf10cfc4f031003c400fc000c00f30033f030f1
noncomputable def c2565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0f030c0fc033f00f380fce0300803c20c3383fce
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2565t⟩
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565tl.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565tr.values = true := by
  decide +kernel
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 15964967497
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff13ffc433f10c3c43cf13cfc4fc313fcc40cfc000c000fc3c0c400f1
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f0fcfc3c3f03c0c303f00cfc3fce0000c03ce0c3383cce03f380c03
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 16156967497
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc033f03f3830ce00f380f330ffc430f10cfc4f031000c000fc003c403c2
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 16220967497
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c20c33833c2cc3c403c23cf08f031003c4c0fc000c000fcf03f030f1
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33ff0cff303fffccc303f00cfc3f33cfccfc3ce00f38c3ce03cccff33
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 16476967497
noncomputable def c2569tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f10ffc40cf10f3c433f13c0c400f1000c000fc033f030f1
noncomputable def c2569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc303f00cfc0f3f03f383fce00f0830ce00f380f33
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2569t⟩
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569tl.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569tr.values = true := by
  decide +kernel
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 16540967497
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc3ff30c0fc0f3300f380fce0cfcc03c20c3c40cc23c0c4003003cf000fc003c430ce
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 16604967497
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc403c20cfc4f3f10ffc400f10c3c40cfc000c000fc3c0c43cf1
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0ff30c0fc033f03ccc0cf300f380fce0ff3803f3
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 15459367497
noncomputable def c2572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f3f3c3103c40fc00c3030f0f0cfc
noncomputable def c2572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffffbc0330fc3fe0f08cfef3f8ffe
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2572t⟩
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tl.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tr.values = true := by
  decide +kernel
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 15523367497
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330bc3103c70f103f30fc00c303cf0f3031
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3f8c03f00ffc20f0b3c23f08cfe
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 15587367497
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffcfef00ffc2cf08fc233fb00203c70f1c3f0030f0f00fcf0c43c2
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 15651367497
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080f1c3c70fc00c3c3c03f3c31
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff003f00fcfe3f0bfc233f8003
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 15779367497
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fc3c233fbcfe03f3c3100c0c3cf0f00f1
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 15971367497
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3fbc03f0c40f100c3c3c03f03c2
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 16163367497
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfef3fbc33f0c40f100c3c3c03f03c2
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 16227367497
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf103f0cfc00c3030f0f3cfc
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffffbc3330fc3fe0f08cfef3f8ffe
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 16291367497
noncomputable def c2580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfef3fbc33f0c40f100c3c3c03f03c2
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2580t⟩
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  decide +kernel
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 16419367497
noncomputable def c2581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe0f08cfef0cfcfcf0c40fc00c3c3c33f00f1
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2581t⟩
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  decide +kernel
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 16547367497
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfef3fbc33f0c40f100c3c3c03f03c2
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 15398591497
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f33fbcfe3f083c2cf0bfc2f0340f1c3c70fc00c00fcf0c7002
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 15398631497
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f08c3e33f80f100c00fcf0c7c0d
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 15398639497
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c233f80f100c00fcf0c7c0d
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 15398663497
noncomputable def c2586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f08cfef3f80f100c00fcf0c7c3d
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2586t⟩
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  decide +kernel
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 15398671497
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf1f0f7c3100c303003f00f1
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 15398695497
noncomputable def c2588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0f08cfef3fbc3103c4cfc00c00fcf3f3c3d
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2588t⟩
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  decide +kernel
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 15398703497
noncomputable def c2589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f1f0f7c3100c00fc0ff00f1
noncomputable def c2589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3c20ff4ffdfff4cfe
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2589t⟩
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  decide +kernel
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 15398711497
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c233f80f100c00fcf0c7c3d
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 15398719497
noncomputable def c2591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0f08cfe30fc0f100c00fcf0c7c3d
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2591t⟩
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  decide +kernel
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 15401767497
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcffefffbcfef0f8cfe0ffbc0233c7cf1f0c4030c0c00fc03c43c2
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 15404967497
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fc0f100c00fcf0c43c2
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 15411391497
noncomputable def c2594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ffcf0c40f10ff33fc00c00fcc3f0ffc
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcfe30fccff3f0bfc2c0083c2cf08cfe
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2594t⟩
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tl.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 15411431497
noncomputable def c2595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc3c230f8cfef0c40f100c00fc0ff3c0d
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2595t⟩
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  decide +kernel
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 15411439497
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3c233f8c3ff0c40f100c00fc0ff3c0d
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 15411463497
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3f83c233f8c3f03c7ffcf0c43fc00c00fc3ff3c3d
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 15411471497
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3df3c43f103c7ffcf0c4cf10ff0cfcf3f03f000c303003f0ffc
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffffe30fccff0ff8cfef3f83c2fff7c02f0f8ffe
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 15411495497
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff3cfc00c00fc33f03fc
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfef0f43c233f8c3f
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 15411503497
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f1f0f7c3100c00fc0ff00f1
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3c20ff4ffdfff4cfe
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 15411511497
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3c233f8c3ff0c40f100c00fc0ff3c3d
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 15411519497
noncomputable def c2602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3c233f8c3ff0c40f100c00fc0ff3c3d
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2602t⟩
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  decide +kernel
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 15414575497
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c233f80f100c00fcf0c43cd
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 15414591497
noncomputable def c2604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c40f1c3c43fc00c00fcc3f33fc
noncomputable def c2604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f37ff10fc73f13fc7c0d
noncomputable def c2604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2604tll c2604tlr
noncomputable def c2604trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30feff0b03e03fb3c2ff370020f08fc2
noncomputable def c2604trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fcffef3f83fecffbffe
noncomputable def c2604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2604trl c2604trr
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2604t⟩
theorem c2604tll_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tll.values = true := by
  decide +kernel
theorem c2604tlr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tlr.values = true := by
  decide +kernel
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2604tll c2604tlr (by decide +kernel) c2604tll_closed c2604tlr_closed
theorem c2604trl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604trl.values = true := by
  decide +kernel
theorem c2604trr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604trr.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2604trl c2604trr (by decide +kernel) c2604trl_closed c2604trr_closed
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 15414615497
noncomputable def c2605t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc3ffe0c0fc03c200f340fcd0c3f8f3f1003c40cf1033f0003003cc000fc3c0c4fff1
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2605t⟩
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605t.values = true := by
  decide +kernel
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 15414631497
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0dfc343f103c7cf1ffc43fcf0c43f000c00f003f3f31
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f33f8ffe3cfc3c230fbfcdf3343cd0c08f3e
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 15414655497
noncomputable def c2607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33fbffd0f0bcfe0ff7c3103c4cfc00c00fcf3f0ffd
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2607t⟩
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  decide +kernel
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 15414663497
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8c3f0f08ffdfff4cfef3f7c3d33f7c3100c00fc03c43fd
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 15414671497
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c233f80f100c00fcf0c43fd
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 15414695497
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7c3dfff3c3103c7cfc0ff00fc00c03f033f0ffc
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fccfef3fbffd0ff4ffd0f08c3f
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 15414703497
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f1f0f7c3100c00fc0ff00f1
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3c20ff4ffdfff4cfe
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 15414711497
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff33fbffd0f08ffef3f40f1f0f43fc00c00fcf0c43fd
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 15417791497
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00df0008f031003c7c0f1f03f003fc000c30030003f3c3fc
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ffcc3ffc3fe0c0ff303f0c3fb30fe3cf080fc23ff0803fe
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 2) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 15417831497
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0df337cf1ffc7c0df0c7f3100c00fc0ff00f1
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffe30fcf3f03f8cfe0f08c3e3cf83fe
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 15417839497
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf3c7ff1f037c3100c00fc0ff00f1
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fcffe0f08cfe0ff8c3f
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 15417863497
noncomputable def c2616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7c3df3f7c3100c00fc0ff00f1
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fcffe33fbcfe0ffbffe
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2616t⟩
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tl.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 15417871497
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdfff4cf1f3c7c3d0ff3c3100c303003f00f1
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe30fccfff3f83fe0f0bc3e33f8ffe
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 15417895497
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7ffdf0c40f1f0f43fc3ff0cfc00c00fcf3f3ffc
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe33fbcfe0ff8c3f
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 15417903497
noncomputable def c2619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c00fc0ff00f1
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fccfe3ff7ffd0f083fe
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2619t⟩
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tl.values = true := by
  decide +kernel
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 15417911497
noncomputable def c2620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0ff83c233f8ffef3f40f1f0f43fc00c00fcf0c7ffd
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2620t⟩
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  decide +kernel
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 15417919497
noncomputable def c2621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ff83c233f8c3ff3f40f1f0f43fc00c00fcf0c7ffd
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2621t⟩
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  decide +kernel
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 15421063497
noncomputable def c2622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fccfef3f83fff3f7c3d33f7c3100c00fc03c43c2
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2622t⟩
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  decide +kernel
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 15421071497
noncomputable def c2623tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03d3c3c7f0f13c0f4f031000c3c030003f000f1
noncomputable def c2623tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0fbf00200f08f3fd3c3f7f0fd0cff7f3fd
noncomputable def c2623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2623tll c2623tlr
noncomputable def c2623trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fffcff8303f0c3fc33fe0c3f8f0fefc3f8f3fe
noncomputable def c2623trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c2623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c2623trl c2623trr
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2623t⟩
theorem c2623tll_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tll.values = true := by
  decide +kernel
theorem c2623tlr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tlr.values = true := by
  decide +kernel
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2623tll c2623tlr (by decide +kernel) c2623tll_closed c2623tlr_closed
theorem c2623trl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623trl.values = true := by
  decide +kernel
theorem c2623trr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623trr.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c2623trl c2623trr (by decide +kernel) c2623trl_closed c2623trr_closed
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 15421079497
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfe30fc3ff0f08cfdf3f7c3100c00fc03c4cfe
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 15421095497
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7ffcf0c40f1f3f03fc00c00fc33f0ffc
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3f0f08cfef3f8cff
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 15421103497
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c00fc0ff00f1
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffccfe3ff7ffd0f08c3f
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 15421119497
noncomputable def c2627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f08cfe30fc0f100c00fcf0c4cfd
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2627t⟩
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  decide +kernel
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 16643367497
noncomputable def c2628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3c4cf1f3c70fc00c303003f00f1
noncomputable def c2628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfceff383cecf08fc2ff0b3ce
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2628t⟩
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tl.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tr.values = true := by
  decide +kernel
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 16646599497
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd3008cf1f3c40cdc3f00f100c303003f30f1
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcfceff3803fff083ce0f0b3c23f0b3ce
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 16646631497
noncomputable def c2630tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x18056b58dc000da00075ac80031a002b5ac80001800eb58dcc45ba00000aa001a3a00003ac80000000000180345a60000018000006000038940623a00015ac8
noncomputable def c2630tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xd100075be9000ce0007595d0030e002b595d0622d00015be901a3c0000395dc45aa0000040d01a2d00003b99c45aa000004550623c0001595d
noncomputable def c2630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c2630tll c2630tlr
noncomputable def c2630trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x18056b2d3a000d100077e3600311002b7e360000600eb2d3a0000000065302000001d6b7c1a0000600eb5be900018056b5be901a2d000003020622d00008d2a
noncomputable def c2630trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x311002b56d700311002b2d72000d10000068f00311000756d700000ad6b7c6200018056b77460622d000035560622d00015556000d100072d72
noncomputable def c2630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25785235270) c2630trl c2630trr
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3371552168937) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x56b500eb5002b500075000150000300000), (unpackWindows 7 4 5 0x1800311000d10622d01a2d0000600000), c2630t⟩
theorem c2630tll_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630tll.values = true := by
  decide +kernel
theorem c2630tlr_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630tlr.values = true := by
  decide +kernel
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c2630tll c2630tlr (by decide +kernel) c2630tll_closed c2630tlr_closed
theorem c2630trl_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630trl.values = true := by
  decide +kernel
theorem c2630trr_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630trr.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25785235270) c2630trl c2630trr (by decide +kernel) c2630trl_closed c2630trr_closed
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 3) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3371552168937) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 16646663497
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f40fd00f4cf1f3c703d03c4c31f0c40fc00c3030c3f30f1
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff38c3fcf3bcce0f38fcec33bfc2033b3c2f0083c23f08cce
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 16646679497
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cf1f3c40fdc3f00f100c303003f30f1
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fcf38fceff3bfc20f0b3c23f083ce
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 16646695497
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x193549863351933400037c64f6ca00355725000000003140464cd0d5261600064c00d586400000851745010001978633cf0000056145d1818f6c355784a000060000d3140000000000c013346000003000001a145d4c5000062618cf4c
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x18f55785b8f0064d585135dc018f54985b8f18f6c35572a1864cd0d58584618f6c35492a18019300000d0f000011745180864cd000006020000000c5180864e40000d57d3db2800d55d74018f5578636d4cd6000d5261401930037e436
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 25993695565) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x55784356154986145d0d55c00d55614435490000c0000), (unpackWindows 6 3 6 0x18f6c01930063c64cd000180000), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 25993695565) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 16646703497
noncomputable def c2634tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7de8000269400000032817de80001234cf58003c99003438c5fd000d26317f400000000601eb30000180000c000de5000d4e317f4
noncomputable def c2634tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x69809c63d74ff00098f5019801c63d41a601318f5d3ee0027b474fb8013ed1003498c7ac400d4e31eb17de80002734cff00038e5
noncomputable def c2634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 820190897) c2634tll c2634tlr
noncomputable def c2634trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3538f58f80678079f2e000c38f58f800d263d63e33d60000c080000065302019e01c7be41a78131ef9069e09c7be4000463dd1a
noncomputable def c2634trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1a78271bc7019e000163c1a78071bc7069e04c6f1c1a7827df5ed3ee002691b4fb8013a46069e04f7d78000463dd6a
noncomputable def c2634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3640924322374) c2634trl c2634trr
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3641863911669) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x982719c6298c4718813100e200240018000), (unpackWindows 7 3 5 0x6b4fb834f019e67ac0030000), c2634t⟩
theorem c2634tll_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634tll.values = true := by
  decide +kernel
theorem c2634tlr_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634tlr.values = true := by
  decide +kernel
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 820190897) c2634tll c2634tlr (by decide +kernel) c2634tll_closed c2634tlr_closed
theorem c2634trl_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634trl.values = true := by
  decide +kernel
theorem c2634trr_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634trr.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3640924322374) c2634trl c2634trr (by decide +kernel) c2634trl_closed c2634trr_closed
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3641863911669) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 16646711497
noncomputable def c2635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cf1f3c40fdc3f00f100c303003f30f1
noncomputable def c2635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fcf38fceff3bfc20f0b3c23f083ce
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2635t⟩
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tl.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tr.values = true := by
  decide +kernel
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 16649767497
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020f08cf1f3c4002c3f00f100c303003f30f1
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff3ce3f3bfce033b0ce3f0bfc200383ce
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 16780967497
noncomputable def c2637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c2f0080c233c40f1c3c7cf100c40fcc3f003c00c3030c0f3031
noncomputable def c2637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffc00cfceff38c030f3bfc2303b3c2f3083c23f0b3ce
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2637t⟩
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tl.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tr.values = true := by
  decide +kernel
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 17100967497
noncomputable def c2638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc20f0b3c23008cf1f3c7c0203c4c31f0c40fc00c3030c3f30f1
noncomputable def c2638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ff00fffcec00f03fcf3bcce0f3b0ce30380ce3338fce
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2638t⟩
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tl.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tr.values = true := by
  decide +kernel
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 17420967497
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf08c0233c7cf1f008c3103c40fc00c3030c3f30f1
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03fff3b03330fc3cecf380ceff08c0ec338fce
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 17740967497
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf08cf1f3c7c02c3f00f100c303003f30f1
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03330fc0ffcf38fceff08c0e0f3bfce
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 16723367497
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0ff33c30c0ff33ce00f0833ce0cf0cf0f1303f000f133cf00030f00c00f3c003f0f002
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 2) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 16915367497
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00200f0b00f1c03f000f13c3c70f3c33cf0c03c000c3c03003cf000fc
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fcc0ffcc00c33c3ccf0c0003c000c33ce30f0b300eccf38c003
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 17043367497
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c30c0fcf00200f0833ce003f000f1000c3c03003cf0f0f1
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 17171367497
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcf4800399933d239e674400000032817a6801cf361e9a4f33cd800016644a040004ecc898000c39e96f0003000379400000000601e930000180000d6645e50003667a5bc
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x658073b6b01973ccedac067800048f33d239da8c8cf4e676a32019f3b3131c067cf33d26000c39d98b8000322530233d20000c080000065302019e01cf498003667662e
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890373642705) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x333c8e79ccec39da7998073b3233b300018000), (unpackWindows 4 3 5 0x19e67a40030000), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890373642705) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 17235367497
noncomputable def c2645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0800f13c3c4f00233cf000fc000c3c03003cf0c0fc
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f0c0ff303f03cfc33c3ccf0833ceccf3b33c3
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2645t⟩
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tl.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 17363367497
noncomputable def c2646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf13c3c400fc3c3f3f0fc0fcf0ff3c000c3c03003cf3ff3c
noncomputable def c2646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ffc0fc33f33cfcff3f30cf38f3ce3c00bf00200f0bf3ce
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2646t⟩
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tl.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tr.values = true := by
  decide +kernel
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 17491367497
noncomputable def c2647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f1003c4f0f1ffcf03f3c3fcf000fcfccf0333c3ccf0f03c000c3c030fc0f00f3c
noncomputable def c2647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f3cfcff3f3fc3cff0333c3cc33f33cf3bf0ce0cf3bf00efc00803c23c33bf3ce
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2647t⟩
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647tl.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647tr.values = true := by
  decide +kernel
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 17555367497
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c7f0f1ffcf000fc003c40f3c0fcf0f03c000c3c030fc0f0ff3c
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff3cfcff3f30c0fff3cefc0cc33ce00f0bf00e3cf3833f3
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 17683367497
noncomputable def c2649tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3cffcf3f33c03cf03f3cfc0f0333c000c3c0303c0f0f33c
noncomputable def c2649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf13c3c43ffc3fff3fffc3cff3f3fc3c3f3f0fc0cff00ffc
noncomputable def c2649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c2649tll c2649tlr
noncomputable def c2649trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0333c3cc33ce3cf3bf3cefc038f0ce3c00bf00200f0bf0ce
noncomputable def c2649trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0ff0cffcf3ff0c0fff03f0cfccf3f3fcfccf0ff
noncomputable def c2649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c2649trl c2649trr
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2649t⟩
theorem c2649tll_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tll.values = true := by
  decide +kernel
theorem c2649tlr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tlr.values = true := by
  decide +kernel
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c2649tll c2649tlr (by decide +kernel) c2649tll_closed c2649tlr_closed
theorem c2649trl_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649trl.values = true := by
  decide +kernel
theorem c2649trr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649trr.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c2649trl c2649trr (by decide +kernel) c2649trl_closed c2649trr_closed
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 17875367497
noncomputable def c2650t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc0fff00f0833ce0cfcc00f13c3c40f3c000c3c030003f0f002
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2650t⟩
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650t.values = true := by
  decide +kernel
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 16662591497
noncomputable def c2651t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fcf00200f0833ce003c4f0f1000c3c030003f00f0d
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2651t⟩
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651t.values = true := by
  decide +kernel
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 16662615497
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcd48003999000c39d94d5a974eb3ad80000000ca040005951281000d6545a500004eca89800000000601a930000180000c000da51a970073ad8
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66800048f019b3b2931c066ceb3b26335239d9ca8cd4d67672a00000194c080002a25302335239d66e4cd4d6759b933520000c080668073b26
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 895968565) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b3b0e76acea39d67598073b2a33b280018000), (unpackWindows 4 3 5 0x19a66a40030000), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 895968565) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 16662631497
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4fcf1f33f000f13c3c400fcf03f00f30000c3c030f3cc00cfc
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff3f3fccf38303fcc0fc03c23cf080c02f3c34f0023f00833ce
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 16662671497
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0ff33ce0c0ff33c200f0833c20cf38cf3d3c3c40f3d303f00030f00c000fc003c4f002
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 2) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 16662695497
noncomputable def c2655tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd9bf9ab40030efe6bd33d2000ee6400000032810001e6d4a04067dfd0ea55cf401df3e00005fcda98000de8756f0003000379400000000601e930000180000de6d5e5173d5f37cf8
noncomputable def c2655tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x67dfcd4d701977f427dc065df37f4e32e63bfb508cb9e6fed42019e000123c0678077f2633d23bfa0d8000006530232e79be6fa4cf480003020000da94c08cf4e6fe836
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874444200937) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19bf877f66f91df37cdc03bf9b5bfa17f340018000), (unpackWindows 6 3 5 0xcb980cf019667a40030000), c2655t⟩
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tl.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tr.values = true := by
  decide +kernel
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874444200937) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 16662703497
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c400f13c3c40cf1f03f00cfc000c3c030003f3ccfc
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcfc303fcc0fc3f3f3cf0833cef3cf4f00200f0b33ce
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 16665767497
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4fcf1f33f000f13c3c400fcf03f00f30000c3c030f3cc00cfc
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff3f3fccf38303fcc0fc0f0ef3c3803c203008fc023cf0833ce
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 16668967497
noncomputable def c2658t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cff303f03cff33ceccf0833ce0c0fc03c23c3c4f002303f00030f00c000fc003c433c2
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2658t⟩
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658t.values = true := by
  decide +kernel
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 16675367497
noncomputable def c2659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffff8c3f0ffbc020f08ffe33c7cfc03c40fc00c303033f3cf1
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2659t⟩
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  decide +kernel
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 16678591497
noncomputable def c2660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc008c0d33c7cf13334c3103c40fc00c3030c3f30f1
noncomputable def c2660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8c3f0ffb3fe3ffb03e03f8fc20f0b3c2ff0b0fe
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2660t⟩
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tl.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tr.values = true := by
  decide +kernel
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 16678599497
noncomputable def c2661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd3008cf1f3c4ccdc3f00f100c303003f30f1
noncomputable def c2661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcffefffb03fff083fe0f0b3c23f0b3fe
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2661t⟩
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tl.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tr.values = true := by
  decide +kernel
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 16678631497
noncomputable def c2662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c303003f0cf1
noncomputable def c2662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbf3e0f0833e3cf83fe
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2662t⟩
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tl.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tr.values = true := by
  decide +kernel
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 16678663497
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf1f0f7c3100c303003f00f1
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfef0083c233f83fe
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 16678671497
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf1f0f7c3100c303003f00f1
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 16678679497
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffff8c3f0ffbc020f08ffe33f4cf1f3c40fc00c303003c7cfd
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 16678695497
noncomputable def c2666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1f0f40f1fff3c3133c7cfc0ff00fc00c303033f0ffc
noncomputable def c2666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f3ffbffef0fccfef3f83c2f3f7c02f0f83fe
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tl.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tr.values = true := by
  decide +kernel
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 16678703497
noncomputable def c2667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3df3c43f133f7c3103c40fc00c30300ff0cf1
noncomputable def c2667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3ffbffe30fccfef3f83c2fff7c02f0f83fe
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tl.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tr.values = true := by
  decide +kernel
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 16678711497
noncomputable def c2668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8c3f0ffbc020f08ffe33f4cf1f3c40fc00c303003c7cfd
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2668t⟩
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  decide +kernel
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 16678719497
noncomputable def c2669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0083c2f0f4cfdf3f40f133c40fc00c3030f0c7cf1
noncomputable def c2669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbffe33fbcfe0ff8c3f
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2669t⟩
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tl.values = true := by
  decide +kernel
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tr.values = true := by
  decide +kernel
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 16681767497
noncomputable def c2670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3ffbffef3fbc3e33f83fef008cf1f3c40fc00c303003c43c2
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2670t⟩
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  decide +kernel
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 16812967497
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30bcf1c3c4cf1f00b0fcc0c703c00c303003f00f1
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc03fff8c0330fc3fecffbfc2cf08fc2f0f8ffe
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 17452967497
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf1f0083c2f0c40f100c303003f0cf1
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 16691367497
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f13ff3ffc33c4cfcf3f03f000c303003f03fc
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe0f0bc3e0ff8c3f
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 16694591497
noncomputable def c2674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd3334ff1ffc7ccdf3c40f133c40fc00c30300ff03f1
noncomputable def c2674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffb3fe3ff8c3ff3f80fec3fb03ef0083c2f0f83fe
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2674t⟩
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tl.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tr.values = true := by
  decide +kernel
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 16694599497
noncomputable def c2675tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf1c3f03fc00c303003f33fc
noncomputable def c2675tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcdc334ccd3fc7ff10337ccd
noncomputable def c2675tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2675tll c2675tlr
noncomputable def c2675trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecffbc3e33fbcfe3f0bfc2f0083c2cf08c3e
noncomputable def c2675trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccff0fff3ff30fc0fffff803fc0ff0ff
noncomputable def c2675tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2675trl c2675trr
noncomputable def c2675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2675tl c2675tr
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2675t⟩
theorem c2675tll_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tll.values = true := by
  decide +kernel
theorem c2675tlr_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tlr.values = true := by
  decide +kernel
theorem c2675tl_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2675tll c2675tlr (by decide +kernel) c2675tll_closed c2675tlr_closed
theorem c2675trl_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675trl.values = true := by
  decide +kernel
theorem c2675trr_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675trr.values = true := by
  decide +kernel
theorem c2675tr_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2675trl c2675trr (by decide +kernel) c2675trl_closed c2675trr_closed
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2675tl c2675tr (by decide +kernel) c2675tl_closed c2675tr_closed
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 16694631497
noncomputable def c2676tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x31404d2c00cf199dc0cff5f0043b8e5b09dcdfbf790040f4e5500064e5cdb001800cd140000000c00b18000300006a2f5cf001a39736c
noncomputable def c2676tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0xd2c0006020000c518086ccf7e8851b3ef9a215cf70d70ad006ee3b175cf40270650063d350d4001395b410008e56d0579f0dfb71
noncomputable def c2676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 42716953) c2676tll c2676tlr
noncomputable def c2676trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x179fbe5ca20067e8bf3b3877ef98e197dfb8e7979cf7dca20008ec406863433d32e00095b180bd6400090e0004d4406b38433df4e
noncomputable def c2676trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x65f9a27bf73dc37afbc6ccf4e1971b3ee3865c65dfa27bf9dcd70dfd8634000b0ff6b270d77bdaf5c35de9dc270dfd9cf400d93f
noncomputable def c2676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 463089614) c2676trl c2676trr
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 49530370) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 2 6 0xdfbef9c37c35d70270a2fe687e88e54e5ee33df3d30cf009003000), (unpackWindows 9 2 6 0x73d1b35e79dc19718d34b006000), c2676t⟩
theorem c2676tll_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tll.values = true := by
  decide +kernel
theorem c2676tlr_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tlr.values = true := by
  decide +kernel
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 42716953) c2676tll c2676tlr (by decide +kernel) c2676tll_closed c2676tlr_closed
theorem c2676trl_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676trl.values = true := by
  decide +kernel
theorem c2676trr_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676trr.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 463089614) c2676trl c2676trr (by decide +kernel) c2676trl_closed c2676trr_closed
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 49530370) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 16694663497
noncomputable def c2677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3df3c43f133f7c3103c40fc00c30300ff0cf1
noncomputable def c2677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3ffbffe30fccfef3f83c2fff7c02f0f83fe
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2677t⟩
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tl.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tr.values = true := by
  decide +kernel
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 16694671497
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0fc4cfdf3f40f133c40fc00c30300ff3cf1
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefff8c3f33fbcfef0083c2f0f83fe
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 16694679497
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd0fc4cfd0ff40f133c40fc00c30300ff3cf1
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe0f0bc3e0ff8c3f
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 16694695497
noncomputable def c2680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd0fc4cf1f3c4cfdfff03fc3ff03f000c303003f00f1
noncomputable def c2680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff8c3ff3ffcfe0ff83c2fff7c02f0f8ffe
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2680t⟩
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tl.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tr.values = true := by
  decide +kernel
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 16694703497
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7cf10fc4cfd0ff00f100c303003f0cf1
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefff8c3ff0fbcfefff7c020f083fe
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 16694711497
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7cf10fc4cfd0ff00f100c303003f0cf1
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefff8c3ff0fbcfefff7c020f083fe
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 16697767497
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c7cf1f0083fc00c303003f00f1
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fcffe33fbcfe0ffbffe
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 16700967497
noncomputable def c2684t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc03c20cff8303f003c4f0f1000c3c030003f0f002
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2684t⟩
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684t.values = true := by
  decide +kernel
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 18003367497
noncomputable def c2685t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0ff33c30c0fcf0030cf3b33ce0cf0cf0f1303f000f133cf00030f00c00f3c003f003c2
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2685t⟩
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685t.values = true := by
  decide +kernel
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 18035367497
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7ffc03c4cf103f03fc00c30300fc0ffc
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f0ff8ffefffbc3f
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 18048167497
noncomputable def c2687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc03f00cfc20f0b3c2ff08cc203c70f1c3f0030c0f00fcc0c7cc2
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2687t⟩
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  decide +kernel
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 18112167497
noncomputable def c2688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3fcf08fc2ff0b0f1c00b0fc00c00fc03c43c2
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2688t⟩
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  decide +kernel
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 18368191497
noncomputable def c2689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f0f0b3c23f0b0f130370fc00c00fc03c7002
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2689t⟩
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  decide +kernel
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 18368215497
noncomputable def c2690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3c2300fc0303c400d00c003c03f0c0d
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2690t⟩
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  decide +kernel
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 18368223497
noncomputable def c2691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f03083c2300c0f100340fc00c003c00c4c0d
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2691t⟩
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  decide +kernel
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 18368239497
noncomputable def c2692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f300c3c2000fc0330340f100340fc00c003c00c40c2
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2692t⟩
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  decide +kernel
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 18368295497
noncomputable def c2693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0bc0303c403003f0c3d
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2693t⟩
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  decide +kernel
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 18368303497
noncomputable def c2694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd03c43f100c00fc0ff0c3d
noncomputable def c2694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f3ff7ffd0f0bc3f
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2694t⟩
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tl.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tr.values = true := by
  decide +kernel
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 18368319497
noncomputable def c2695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c00fc03c43c2
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2695t⟩
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  decide +kernel
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 18451367497
noncomputable def c2696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0e300fc0303c43c200c003c03f000e
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2696t⟩
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  decide +kernel
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
