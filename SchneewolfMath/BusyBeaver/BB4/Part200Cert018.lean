import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1553M : Machine 4 := unpackMachine4 780655457
noncomputable def c1553tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dc03c430f1cc3c7c0fc000c0c030303f000f1
noncomputable def c1553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fcbf3cd0cf3733cd3cf340032
noncomputable def c1553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1553tll c1553tlr
noncomputable def c1553trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc3cef0f3803ce0003800cec033b03ce
noncomputable def c1553trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1553trl c1553trr
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1553t⟩
theorem c1553tll_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tll.values = true := by
  decide +kernel
theorem c1553tlr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tlr.values = true := by
  decide +kernel
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1553tll c1553tlr (by decide +kernel) c1553tll_closed c1553tlr_closed
theorem c1553trl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553trl.values = true := by
  decide +kernel
theorem c1553trr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553trr.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1553trl c1553trr (by decide +kernel) c1553trl_closed c1553trr_closed
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 790255457
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x48065b1d0001b74ca05368800060d00015dba7c00048eae9d800139aba760000000328100383ab9732d160ebbcb8b4599aef2e009b000389400000000602d160000180026db74e25000e66ae5cc
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x329d20c0004ca7483026c01d5d1800e0ebb72e00399aedcb809b6f3574600000194e081c5ef35db94da35db9935368d779ab10001574f8953688003ab1071601d76e40003a65382
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1269193501) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x66bb1d775de779a8075dba75dbb3570eae74ca01940018000), (unpackWindows 5 3 5 0x1c026c9b440048000), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1269193501) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 793455457
noncomputable def c1555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f0c3fc30cf0cf3c303f0c3f033fc0c0f0000c0c030333c0c03c
noncomputable def c1555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c433f1003c430f1cc3c40f310fcc43331cc0c40331cccc73f31
noncomputable def c1555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c1555tll c1555tlr
noncomputable def c1555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf343fcd0f3373ccd0cf373f0d0c337300d0ffc73ff1ccc3730cd
noncomputable def c1555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fccc3ce03f38cfce03338ccce033c803f23033803ce
noncomputable def c1555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c1555trl c1555trr
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1555t⟩
theorem c1555tll_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tll.values = true := by
  decide +kernel
theorem c1555tlr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tlr.values = true := by
  decide +kernel
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c1555tll c1555tlr (by decide +kernel) c1555tll_closed c1555tlr_closed
theorem c1555trl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555trl.values = true := by
  decide +kernel
theorem c1555trr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555trr.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c1555trl c1555trr (by decide +kernel) c1555trl_closed c1555trr_closed
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 806255457
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c4f0f1fc3f000f10c3c430fccc3f3c030000c0c030303f0f0fc
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff80ff30cffb33fe3cff803f200ffbf00dcc034f00d0cf34c3fe
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 809455457
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c400f10c3c4c0fc000c0c030300f33031
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc03fe30ff803f20c33730cd0cf34c0fe
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 822255457
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4e2600018341c58ef1ae80000000ca05ce58ef1ae8e2f4000e7700048ef1ae0e3963bc6ba000e0ef15d4e39c3bc57501c70ef15d40270000e6500000000180c4d800006035360000180739c3bc5751cbd00039dc
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x329d20dcbd00778cee2f401de3380000065382e39601df5141c58077d45027001de3397a98003bb1003978d5cb53898003bb1e39d78d5cb40048065c1d000178d7895ce75e3572d071d78d5cb5ce58077d45
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1626047776269) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x771de201940018000), (unpackWindows 14 3 5 0xe717a72f404e17a9a713071dc739ce7038be396e72c0048000), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1626047776269) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 825455457
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc43ff10cfc430f1cc3c733f1cc0c4c3fc33ff0c03c000c0c030303f000f1
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff80ff330ff8c0fe00ff80ffe00fc83fcdcff3433cdcc03730cdccf340ff2
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 831855457
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3730f1cc03433cdf03f000f1000c0c030303f030f1
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcfc3fe00fc803fe30ff80ff3
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 774255477
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcbf3cd00fcb33cdcc3c433cd3cf3700f1f03f000f1c03f00030300c000fc303f030f1
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3f0f3b03ce30f3b300ef0fc8300e00f380ff3
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 780655477
noncomputable def c1562tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c4300d0c3c730f13c3c7c0fc003c7c030000c0c030303f300f1
noncomputable def c1562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3b000ec0fc8c3f2f0fc80032300c8f3cd0cf3733cdfcf3403f2
noncomputable def c1562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1562tll c1562tlr
noncomputable def c1562trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3bf3cef0f3833ceccf3803cec0f38c0ce0033b00cef0338c3ce
noncomputable def c1562trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3c03cc30f3cc3cccff3
noncomputable def c1562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1562trl c1562trr
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1562t⟩
theorem c1562tll_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tll.values = true := by
  decide +kernel
theorem c1562tlr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tlr.values = true := by
  decide +kernel
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1562tll c1562tlr (by decide +kernel) c1562tll_closed c1562tlr_closed
theorem c1562trl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trl.values = true := by
  decide +kernel
theorem c1562trr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trr.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1562trl c1562trr (by decide +kernel) c1562trl_closed c1562trr_closed
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 822255477
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff300fcb303e003c40030303f033cd
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 9731055497
noncomputable def c1564tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13466633cd8dd1998cf2a1fba00197c47ee919e5f113460000ca80000000060009a0003794026919d9e537460000ca8
noncomputable def c1564tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26800298f409a46798b17ee919e62c409a00198b1000119d8a040048065a1d00133b16875fba00198b1
noncomputable def c1564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1564tll c1564tlr
noncomputable def c1564trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4cf319d200013b14e0800483319d2a3f60cc674a8fdcf31a4d7ee919a98f409a467663da3f60cc69340000065382
noncomputable def c1564trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d1f98cedbf7478000567dd1f98cd59c0006633b270000329d20c00058a74834d1e000143d347e633ddb
noncomputable def c1564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2816910498258) c1564trl c1564trr
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2180232816189) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x233c80198ced98ce79883319d8a01940018000), (unpackWindows 6 3 5 0x28fdbf7402689a3c0048000), c1564t⟩
theorem c1564tll_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tll.values = true := by
  decide +kernel
theorem c1564tlr_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tlr.values = true := by
  decide +kernel
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1564tll c1564tlr (by decide +kernel) c1564tll_closed c1564tlr_closed
theorem c1564trl_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564trl.values = true := by
  decide +kernel
theorem c1564trr_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564trr.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2816910498258) c1564trl c1564trr (by decide +kernel) c1564trl_closed c1564trr_closed
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2180232816189) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 21251055497
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3303f00fc80ff3003c40030303f033cd
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 771055537
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfcd0fc8ccd03c43f10f343fc03f30fc3fc003033c03f0c0f33fc
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 774255557
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc83ce33343f13fc4fcd03c43fccff00fc00c303cc3f0cf1
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 777455557
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf10ff33fc03c40fc00c003cc0f30fc
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f20f383cd3fc40cd3334fcd
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 780655557
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c4cf13fc70fc00c3030c0f33fc
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce03cc00e3f340320fc80ce
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 790255557
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383f33f34ff133343f203c70fccff303c00c0330ccf0cf1
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 793455557
noncomputable def c1571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc83ce3f34ff133340f203c73fc0cc733c00c303cc3f0cf1
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1571t⟩
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  decide +kernel
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 796655557
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3f20f380f33334fcd3fc4c0d3c34332
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 799855557
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330fcc3f23334fcd0f380f133c70fc00c303ccff0ff1
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 806255557
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff33fc3ff30fc00c303c03f0cfc
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f20ff83cd0fc4ff13334fcd
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 809455557
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f33334fcd0fc80f133c70fc00c303ccff0ff1
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 822255557
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f33f34ff133343f233c73fc03c703c00c03f0c3f03f1
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 825455557
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fccfcd3fc4ccd0fc80f133c70fc00c303ccff03f1
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 828655557
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f33334fcd0fc80f133c70fc00c303ccff0ff1
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 831855557
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f33334fcd0fc80f133c70fc00c303ccff0ff1
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 2051055577
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf0fc8fcd33c8ff203c43fccff00fc00c303cc3f0ccd
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 3331055577
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0ff33fc03c40fc00c003cc0f30fc
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff20fcccf20f34fcd03c83f2
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 8451055577
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf0fc8fcd33c8ff203c70fccff303c00c0330ccf0ccd
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 9731055577
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc83f333c8fcd03c83f203c73fc0cc733c00c303cc3f0ccd
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 16131055577
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff33c83f23fc80f133370fc00c303ccff0fcd
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 21251055577
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff0fc8fcd33c8ff20fc73fc03c703c00c03f0c3f0ccd
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 22531055577
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffc3f23f34cf23fc80f10fc70fc00c303ccff0ccd
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 23811055577
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff33c83f23fc80f133370fc00c303ccff0fcd
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 25091055577
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff33c83f23fc80f133370fc00c303ccff0fcd
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 774255597
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccd03c4cf1f3c70fc0ff303c00c303003f33fc
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f30f38fce3f37fcd0fcbfce
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 777455597
noncomputable def c1590tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c7f0f10c3c400f1c03c730f1303f3003cf00f3c030000c0c030000f3c0fc
noncomputable def c1590tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd00fcb33cdfc33433cd3cf34c0cdf033400cdcc037f00dc0334f0cd
noncomputable def c1590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1590tll c1590tlr
noncomputable def c1590trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3003ccf3cefcf3b00f30cf38c3cef0f3803ce30fcbc3f2c0f3b33ce
noncomputable def c1590trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcff3f303fcf33f3fc3cc33f33cfcf0ff3
noncomputable def c1590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1590trl c1590trr
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1590t⟩
theorem c1590tll_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tll.values = true := by
  decide +kernel
theorem c1590tlr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tlr.values = true := by
  decide +kernel
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1590tll c1590tlr (by decide +kernel) c1590tll_closed c1590tlr_closed
theorem c1590trl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590trl.values = true := by
  decide +kernel
theorem c1590trr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590trr.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1590trl c1590trr (by decide +kernel) c1590trl_closed c1590trr_closed
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 780655597
noncomputable def c1591tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f10c03730f1c03c430f13c3c4c0fcf03f3c030000c0c030f00f000f1
noncomputable def c1591tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xec0038c3f200fcb03f2f0fc8f3cdfcf3433cd3c337f0cdccf340032
noncomputable def c1591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1591tll c1591tlr
noncomputable def c1591trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03ccf3ce0cf3b33cefcf3b03ce30f3bc0cec0338c0ce00f3bc3ce
noncomputable def c1591trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcff3f303fcf33f3fc3cc33f33cfcf0ff3
noncomputable def c1591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1591trl c1591trr
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1591t⟩
theorem c1591tll_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tll.values = true := by
  decide +kernel
theorem c1591tlr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tlr.values = true := by
  decide +kernel
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1591tll c1591tlr (by decide +kernel) c1591tll_closed c1591tlr_closed
theorem c1591trl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trl.values = true := by
  decide +kernel
theorem c1591trr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trr.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1591trl c1591trr (by decide +kernel) c1591trl_closed c1591trr_closed
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 793455597
noncomputable def c1592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c0fc33f0c0f00f000c3030ccc30f0
noncomputable def c1592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc43f13fc4cf1cff033103c7cf1
noncomputable def c1592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1592tll c1592tlr
noncomputable def c1592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c1592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf30f38fceff3bcf3
noncomputable def c1592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1592trl c1592trr
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1592t⟩
theorem c1592tll_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tll.values = true := by
  decide +kernel
theorem c1592tlr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tlr.values = true := by
  decide +kernel
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1592tll c1592tlr (by decide +kernel) c1592tll_closed c1592tlr_closed
theorem c1592trl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592trl.values = true := by
  decide +kernel
theorem c1592trr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592trr.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1592trl c1592trr (by decide +kernel) c1592trl_closed c1592trr_closed
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 796655597
noncomputable def c1593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3c37f0d3334c0df3c4ff1ffc7c0d
noncomputable def c1593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1593tll c1593tlr
noncomputable def c1593trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383f2ff340320cc800e
noncomputable def c1593trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f30f38fceff38cf3
noncomputable def c1593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1593trl c1593trr
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1593t⟩
theorem c1593tll_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tll.values = true := by
  decide +kernel
theorem c1593tlr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tlr.values = true := by
  decide +kernel
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1593tll c1593tlr (by decide +kernel) c1593tll_closed c1593tlr_closed
theorem c1593trl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593trl.values = true := by
  decide +kernel
theorem c1593trr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593trr.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1593trl c1593trr (by decide +kernel) c1593trl_closed c1593trr_closed
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 809455597
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334cf1f3c7c0dc3f33fc00c3030c0f00f1
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff33ffbffeff343f20ff8cf3
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 825455597
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3337cf103c4cf10fc70fc0ff303c00c303003f33fc
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fcc3fe3ffbfcd0f34fcd0fcbffe
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 828655597
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334cf1f3c7c0dc3f33fc00c3030c0f00f1
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff33ffbffeff343f20ff8cf3
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 771063217
noncomputable def c1597tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0334c00df0034c0cd003c700f1000c00031c00c7000d
noncomputable def c1597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cbf3cd003cb00f20cf3733cdcc334f0cdfc334f3cd
noncomputable def c1597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1597tll c1597tlr
noncomputable def c1597trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfccc3f3f0fcc33f3f0fc803f300fcb03f230fcb03f3
noncomputable def c1597trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcfcc0ff3c3fcfcff3
noncomputable def c1597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1597trl c1597trr
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1597t⟩
theorem c1597tll_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tll.values = true := by
  decide +kernel
theorem c1597tlr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tlr.values = true := by
  decide +kernel
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1597tll c1597tlr (by decide +kernel) c1597tll_closed c1597tlr_closed
theorem c1597trl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trl.values = true := by
  decide +kernel
theorem c1597trr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597trr.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1597trl c1597trr (by decide +kernel) c1597trl_closed c1597trr_closed
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 774271237
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f230fc8f3cdfcf3403f2c03c433cd000c3000c003c733cd
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33033bc0ce03fcfcff3
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 774271277
noncomputable def c1599tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf34f00dfc03700f1000c3000c003c4300d
noncomputable def c1599tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc8c0323cf37f3cd000cbc032
noncomputable def c1599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1599tll c1599tlr
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff0f3cc3ccf0f3c03ccc0cef033800f30c3cc0ff3
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1599t⟩
theorem c1599tll_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tll.values = true := by
  decide +kernel
theorem c1599tlr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tlr.values = true := by
  decide +kernel
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1599tll c1599tlr (by decide +kernel) c1599tll_closed c1599tlr_closed
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 774271297
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fcbf3cdccf34f3cd00fc800f1c03c7000c000c0000c0c0c433cd
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcc003303fccc0ce0033b00cef033b0ff3
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 774271337
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccc3033030c003300330000c0c030330c3000c
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccccce00f3803f20c3c40cf10cf34c0ce
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 774271377
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cc0ff30c3cc03f230338f0f3300cbf00d0cf3400f1000c3000c3c037c032
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 774271397
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fc8c0ce300cc00f1000c3000ccc0c433cd
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 774271437
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f2c0fc8f3cd0cf3733cdfcf3700f100337003c000c03030003c700cd
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccc0cef0fc8000ef0338cff3
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 2) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 2) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 2) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 774271457
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fcbf3cdccf34f3cd00fc800f1c03c7003c000c0003c0c0c433cd
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccc0ce0033b00cef0338cff3
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 774271497
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcbc3f200fc8f3cdfcf3703f20cf3400f1c03c4c03c000c3003c3c0c733cd
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcf303303fcf30cef033830ce0c0cf0ff3
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 774271537
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff000f100ff303fc03ff0cff0c00f0c3f0000c0c0f003fc300fc
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfce03fccc0ce30f380fce0ff3403f203fc43ff10cf340ff2
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 774271597
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cbf00d0cf37300d000c3003c003c4f00d
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccf0f3fc3cc30f300fc8c0ce303cf30f3
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 777471217
noncomputable def c1609tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf34f00dfc037000d000c000f1c03c4300d
noncomputable def c1609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc8c0323cf37f3cd000cbc032
noncomputable def c1609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1609tll c1609tlr
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff0f3cc3ccf0f3c03ccc0cef033800f30c3cc0ff3
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1609t⟩
theorem c1609tll_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tll.values = true := by
  decide +kernel
theorem c1609tlr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tlr.values = true := by
  decide +kernel
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1609tll c1609tlr (by decide +kernel) c1609tll_closed c1609tlr_closed
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 2063871217
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcbf3cd00fcb03f20cf3733cd000c000f1c03c4f3cd
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003f3ff33ffcffff333fcfcff3f03380ff3c3fcc3ff3
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 8463871217
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20c3c40cf10cf340330000c0c030330c000f1
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f030f0033f000f3333803ce03fcf0c0f
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 14863871217
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f2c0fc8c3f2fcf3733cd3cf3403f2c033700f1003343031000c03030003c433cd
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003ffffcc003fcffcfcff30ffccfff3c3fcc003303fccc0ce0033b00cef0338cff3
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 21263871217
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3403f203fc43ff10cf34cff0003c4c3f0000c0c0f003fc033f1
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffc3fff00ff00fff03ff33f380ff330338c3ce03f3b003f
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 790271217
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3ce0c3800ec03b30e3f340cd3334f3000c0c3003c43f2
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 793471217
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c33b3cecc383f2c0380ce3f340f1333433100c0c313cc40f2
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 8476671217
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0cfc33b00ecc3b3ce3cc8fcd30c80f100c033033343f2
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 21276671217
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf383f3cc383f2c03b0ce30c8ccd3f340f100c03f00fc4f32
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 2079871217
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f343f1ffc4ccdf0c40f100c00f00fc3cf1
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf330fcf3cec03b0ce3338fce
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 8479871217
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2ffc4ccd3f340f100c3c31fcc7cf1
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf330fcf3cecc3b0ce3338fce
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 21279871217
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f343f1ffc4ccdfcc40f100c00f0f0c7cf1
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc333ccc3f3333b3cec03b30ec338fce
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 806271297
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fc8c0fe300cc00f1000c3300ccc0c433cd
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 2) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 806271337
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe03fcc33cd00fc8003ecc03000f1000c030303003000cd
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 806271497
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03303fcff0fe303f8f0fe3c0cc00f10cf37f03c000c3303cfc0c403f2
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 2) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 806271537
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff0cffc0cff003fc30ff333fc0c3f3303c303f00ff0000c033f00ffc330fc
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff80ff330ff8c0fe00ff80ffe00fc80fcd0ff340ff1cfff000f10cf340ff2
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 14895871217
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0c33730cd3c334f031000c0f030fc0c000f1
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03fcc0cc0ff3cc0fc30fe300fbc03e303fb30fe
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 822271217
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fecff80fe0fcb03ec3f83cd0fc4ccd3fc003033c03f003c4fcd
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 825471217
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcf0fe0fcb03e0ff8ff13334cf100c00f10fc4fcd
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 8508671217
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cfc3fb03eccfb3fe0fc8fcd33c80f100c03303334ff2
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 21308671217
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ffc3f8ff2c0fb3fe33c8ccd3f340f100c03f00fc43f2
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 2051079237
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcd0fcbccdc3c4ccd3f343cccf300cc00c000cc3300f1
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3cff3ffcc3f33fcbff2cfcf00f
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 2051079257
noncomputable def c1631tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f10033700f1000c400f1303c703cc30f33000c000c3003000f33c3cc
noncomputable def c1631tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f20cfcb03f2c03c803f230fc8f3cdfcf3433cd0c33730cdccf3400f2
noncomputable def c1631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1631tll c1631tlr
noncomputable def c1631trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff33ffcfcff3c3fcccff30ffccc3f3f0fcc03f33cfcbf3f2c0fcc0ff3
noncomputable def c1631trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcff3f3c3fcfcff3c0fcfc3f3cc0cf0003cc00ff033ccfcf
noncomputable def c1631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c1631trl c1631trr
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1631t⟩
theorem c1631tll_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tll.values = true := by
  decide +kernel
theorem c1631tlr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tlr.values = true := by
  decide +kernel
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1631tll c1631tlr (by decide +kernel) c1631tll_closed c1631tlr_closed
theorem c1631trl_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trl.values = true := by
  decide +kernel
theorem c1631trr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trr.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c1631trl c1631trr (by decide +kernel) c1631trl_closed c1631trr_closed
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 2051079357
noncomputable def c1632tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030cc3c33000cc0fc30ff0c30330f30c03c30c30000c30030c0cc30cf0
noncomputable def c1632tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3133cc40331300c4cc3130cc703cc03f330cccc03300ccc00f330fcc
noncomputable def c1632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c1632tll c1632tlr
noncomputable def c1632trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f20cfc80cf20ff3430f20f3c830cd0f334c3f1303c4ccf133fc433cd
noncomputable def c1632trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcf3333c03cf30f3cc30f33c3cc00f00fcc0ff33303cc0cf
noncomputable def c1632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1632trl c1632trr
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1632t⟩
theorem c1632tll_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tll.values = true := by
  decide +kernel
theorem c1632tlr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tlr.values = true := by
  decide +kernel
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c1632tll c1632tlr (by decide +kernel) c1632tll_closed c1632tlr_closed
theorem c1632trl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632trl.values = true := by
  decide +kernel
theorem c1632trr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632trr.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1632trl c1632trr (by decide +kernel) c1632trl_closed c1632trr_closed
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 2051079437
noncomputable def c1633tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcf0f00fcc3f003c00c0c30f0c0c3c
noncomputable def c1633tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337ffc0ff33fc3ff00f1
noncomputable def c1633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1633tll c1633tlr
noncomputable def c1633trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33fcbff20fcc3f2f334fcdff373f2
noncomputable def c1633trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfffcc00fc03c3cf
noncomputable def c1633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1633trl c1633trr
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1633t⟩
theorem c1633tll_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tll.values = true := by
  decide +kernel
theorem c1633tlr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tlr.values = true := by
  decide +kernel
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1633tll c1633tlr (by decide +kernel) c1633tll_closed c1633tlr_closed
theorem c1633trl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633trl.values = true := by
  decide +kernel
theorem c1633trr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633trr.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1633trl c1633trr (by decide +kernel) c1633trl_closed c1633trr_closed
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 2051079477
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fc830323cf37f3cd00fcb00f10cf37003c000c0003c003c733cd
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cffffcc00cfc033c3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 2051079557
noncomputable def c1635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f103fc70ffc003c4c0f100ff303fc000c3003cc03f00ffc
noncomputable def c1635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3c0ff33033cc3cf0cfc80ff20cf343fcd00fc83ff2
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1635t⟩
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tl.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tr.values = true := by
  decide +kernel
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 2051079577
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f23f34ccdf337fcd03c43fccff00fc00c003cc3f30f1
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cfc03f0cfcf3f3f33fcfff2cfc8ff20fcfff3
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
