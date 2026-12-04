import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c1699M : Machine 4 := unpackMachine4 15637447287
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c4ff310c3c4f3313f0c433310fcc40c310c0c4f03100c30000000c000f00000c43c31
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc3c3f00cfc303f0330c003f030fc0fce0f33803ce0c3383ff1003c800ce0333800c3
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 15765447287
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0f0cc3f3f380f233380c3f3c7c31fcc430c000030000c7ff1
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 15829447287
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0f0cc3f3f380f233380c3f3c4331fcc4031000030cf0c7ff1
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 15893447287
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f3c7ff10ccbc31000030c00c7f31
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfc330fccc33338fce030c3c3
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 15957447287
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc3c330fc3033f38003030c0f2f3c7ff1f0c40000c30031fcc4cce
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 16213447287
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3200c7031f0c730c3c3300c000000c0c33f0c
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0cc0f3c3ccccef33bcf2c3c8cf23038033
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 16277447287
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccce03cfc31000030c00c40f2
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 16405447287
noncomputable def c1706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc3f330fcfce03c8cce03cfcf10cc7f3100c40000f0030cf0c7ff1
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1706t⟩
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  decide +kernel
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 16597447287
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33380f30fcfc31000030c00c40f2
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 15381447327
noncomputable def c1708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f03c8cce3f3bf31f3c4031000030cf0c7ff1
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1708t⟩
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  decide +kernel
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 15381447347
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f03c8cce3f3bf31f3c4031000030cf0c7ff1
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 15445447367
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c313cc430c00c4c31cc030c000030000c033c0
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcfce300cf0303c80cef3c7ff100c8cce
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 15573447367
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c80c320f0cb3c32f0c30003100000030c30c30f031
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fcf303fcc0c303f0c33b30ce003c8c0f2f03c83303
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 15637447367
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x45382000f3d5b2a5546ead99c101db6cc1224000660228101da00012240039756ca9551a0000a0407500bab5001d599ead40000013a71c000000004000005b30100000104e9c700000002281
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1d400269ac0756609a6b000e04e94eceaa00006a73aa96cc1a9c003c13a53b000e0009a5c003e609d363aa96ccf4d8eaa0005d3600009d38e080006ad981e000e00274d8003e602697
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67392386) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x199ea09d013a0175ab667ab1756b6676cc33048009000b98080010000), (unpackWindows 4 3 5 0x3aa803a80038000), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67392386) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 15765447367
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf0330fcfce03c8cce300fff1fcc7cf100c4000003030cf0c4032
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 15893447367
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf0330fcfce0038cce300c032f3c7ff1f0c40000c30031fcc40f2
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 15957447367
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4f31fcc7cf100c4c3100003000c33c31
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3c0c03f30fcfce03c80ce3338c03
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 16149447367
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3cccc3f3f380f23338c33ffc7f31f3c4031000030cf0c4032
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 16213447367
noncomputable def c1717tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c5602d1d10075d1d27445c574749d1007580b4744000004d1c70075c9d27440000000040000049d271c00014749c71715c9d2744
noncomputable def c1717tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ae25a3a4b8eb8ba4e92e8ae2e93a4b8003968e92e0000e938e08000268e38200000008a04076800048900000114e08003ba4e92e
noncomputable def c1717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586587763329) c1717tll c1717tlr
noncomputable def c1717trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ae20001a5d715968e8ca5c56001634807580098d201d6e93a329715ba4e8ca3ae200168da2b88005a36000e00268d8075968e8ca
noncomputable def c1717trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe04d16ee2b8d1d25bb3ae202d16ee2b880b45bb8ae327496ec003d1d25bb3ae20001a9c003c9d25bb3ae327496eceb8d1d25bb
noncomputable def c1717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533975) c1717trl c1717trr
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386012203310) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x9a00b4a3a52748b473a4e001200140010000), (unpackWindows 6 3 5 0x22b89d715c5603ac0038000), c1717t⟩
theorem c1717tll_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tll.values = true := by
  decide +kernel
theorem c1717tlr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tlr.values = true := by
  decide +kernel
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586587763329) c1717tll c1717tlr (by decide +kernel) c1717tll_closed c1717tlr_closed
theorem c1717trl_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717trl.values = true := by
  decide +kernel
theorem c1717trr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717trr.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533975) c1717trl c1717trr (by decide +kernel) c1717trl_closed c1717trr_closed
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386012203310) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 16277447367
noncomputable def c1718tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c5602da510075da549445c57695251007580b6944000004d9c70075d25494400000000400000525471c00016951c71715d254944
noncomputable def c1718tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ae25b4a8b8eb8ca92a2e8ae32a4a8b800396d2a2e00012a38e0800026ce38200000008a04076800048900000114e08003ca92a2e
noncomputable def c1718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586587763329) c1718tll c1718tlr
noncomputable def c1718trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ae3495172c003d2545bb000f69516ec00381365bb8ae20001a5c00380026973ae20016cda2b88005b36000e0026cd8eb880006a7
noncomputable def c1718trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d6002636c07596d28d35c565b4a34d71580058db8ae202d972c075ca928d33ae3695172e2b8da545cb3ae202d972d715ca928d3
noncomputable def c1718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386074879435) c1718trl c1718trr
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386012482094) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x9b00b6b4a94950b694a92001200140010000), (unpackWindows 6 3 5 0x22b89d715c5603ac0038000), c1718t⟩
theorem c1718tll_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tll.values = true := by
  decide +kernel
theorem c1718tlr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlr.values = true := by
  decide +kernel
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586587763329) c1718tll c1718tlr (by decide +kernel) c1718tll_closed c1718tlr_closed
theorem c1718trl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trl.values = true := by
  decide +kernel
theorem c1718trr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trr.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386074879435) c1718trl c1718trr (by decide +kernel) c1718trl_closed c1718trr_closed
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386012482094) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 16405447367
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbf31f3c7ff10f30031000030c0333c31
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f33ccff330fcc3303c8cce3f38f33
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 16533447367
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7f31f3c403100003000c33c31
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3330fcfce03c80ce3338c33
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 15445447387
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3f380f23338003f3c7c31fcc430c000030000c7ff1
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 15509447387
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3f380f23338003f3c4331fcc4031000030cf0c7ff1
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 15637447387
noncomputable def c1723tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x105e5b2c5947800028100000008a040778000589021859f2d400864e7cb5000000000400000017c81c021802f2d40000717c86c
noncomputable def c1723tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x72d9da2651e59ce7c5947ce739f100000114e0994780059f106de02f17641b7967c5d906df39f176594780b39f1
noncomputable def c1723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1157196977) c1723tll c1723tlr
noncomputable def c1723trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10ca00007af432939cf8f80002f90403000e0009e5d0ca00b3e3e000e002f8f800d978be3e00373e2f8f90ca1673e3e
noncomputable def c1723trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x864f8ba7300373e59f9c086000ba7302185e2e9cc004717c643432859f1ebd0ca4e7c7af001005f190c00d97967e7
noncomputable def c1723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153736361903) c1723trl c1723trr
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153735614014) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9cf859f38be017c01793e58bcb4e732ce602ce7c5978b001600140010000), (unpackWindows 6 3 5 0xda194021800200038000), c1723t⟩
theorem c1723tll_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tll.values = true := by
  decide +kernel
theorem c1723tlr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tlr.values = true := by
  decide +kernel
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1157196977) c1723tll c1723tlr (by decide +kernel) c1723tll_closed c1723tlr_closed
theorem c1723trl_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723trl.values = true := by
  decide +kernel
theorem c1723trr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723trr.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153736361903) c1723trl c1723trr (by decide +kernel) c1723trl_closed c1723trr_closed
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153735614014) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 15765447387
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcfce03c8cce000ff31f3c4031000030cf0c7ff1
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 15829447387
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcfce03c8cce000ff31f3c4031000030cf0c7ff1
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 15893447387
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcbcf1ffc7c31000030c00c7f31
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fc0030038cce3f38c03
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 15957447387
noncomputable def c1727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcfce03c8cce000ff31f3c4031000030cf0c7ff1
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1727t⟩
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  decide +kernel
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 16149447387
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc403100003000c30c31
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03330fccceffc40f20338fce
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 16213447387
noncomputable def c1729t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cc303ffc03830ce030ccf0310ccc8030c00000f00c000c400f2
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1729t⟩
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729t.values = true := by
  decide +kernel
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 16277447387
noncomputable def c1730tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x788000589025f5af3171f78800028100000008a0409780bcc5c00000000400000017c91c0001c6f309009796bcc5c
noncomputable def c1730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800be467de35ad6bc400000453824bee0017919f7880b5af102765af1b8409dd6bc6e17de20016bc5f7896b5af1
noncomputable def c1730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42279356129) c1730tll c1730tlr
noncomputable def c1730trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12fb80bc8b70000de6120c00380028974bee00022bc004d78de6e4bee5ad79192fbd6b5e4600125e379b80002f92483
noncomputable def c1730trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25f5e36fcc097800bbf3025e5e36fcc004817c7cb4bef5af22dc0049798dbf00135e636fc004f1bc7e3
noncomputable def c1730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304485939383) c1730trl c1730trr
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304462843462) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2b5e16bce37805f005e56b52d6a02d6bc6978d001600140010000), (unpackWindows 5 3 5 0x25f7025e00240038000), c1730t⟩
theorem c1730tll_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tll.values = true := by
  decide +kernel
theorem c1730tlr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tlr.values = true := by
  decide +kernel
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42279356129) c1730tll c1730tlr (by decide +kernel) c1730tll_closed c1730tlr_closed
theorem c1730trl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trl.values = true := by
  decide +kernel
theorem c1730trr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trr.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304485939383) c1730trl c1730trr (by decide +kernel) c1730trl_closed c1730trr_closed
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304462843462) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 16405447387
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00ccc3f333bff103c8fcefcc7c310cc430c00000c000c7cf1
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 16533447387
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcfce03c8cce00cff31f3c4031000030cf0c7ff1
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 16597447387
noncomputable def c1733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f00cccce3f380f3ffc7f31f3c4031000030cf0c40f2
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1733t⟩
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  decide +kernel
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 15381471427
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c340f233380310000cc00cf3c31
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 15381551427
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dfcf0031f0c433c0000cc0f300f3c
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcce30ffcf2fcf40f233c8cce
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 15381447447
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcfce30fccceffc40f20f3bcf1fcc4cf100c40000c0033cf0c4ff1
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 15381447467
noncomputable def c1737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccce33cbcf2f338031f0c4f3c000033cfcf00f2
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1737t⟩
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  decide +kernel
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 15765447487
noncomputable def c1738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccce330fc31000033c00c40f2
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1738t⟩
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  decide +kernel
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 15893447487
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3f0cc3f3f3830e3338cc3ffc7f31f3c4031000033cf0c40f2
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 15957447487
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1fcc4cf1f3c403100003000cf3c31
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3f0cc3f0cfcfce03c8cce0f38cc3
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 16213447487
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7f3c00c433c0000c3cf0f0f3c
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccf3f3cfcce03cbc0e333bc33
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 16277447487
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccf3333bccef3cc031f0c4f3c000033cfcf00f2
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 16533447487
noncomputable def c1743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcff330fcfce33383ce33cfff1fcc7cf100c40000c0033cf0c40f2
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1743t⟩
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  decide +kernel
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 15381447527
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f333bff103c8fcefcc7c310cc433c00000c000c7cf1
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 15381471547
noncomputable def c1745tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a44a066d545f48cc54da0000a0400000022813b5402d23326d500b48cc00000000400000013489c000117d2270ed545f48cc
noncomputable def c1745tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db17d151553680b454501da04d1515536813454501dafa45ea5536be917a901da000122407696917a954da5a45ea407680b4545
noncomputable def c1745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65606273) c1745tll c1745tlr
noncomputable def c1745trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b540026748ed500059d29b540016748ed500099d2000e00268d8003d22fa3600000114e0800052253826aa600168d9aa9d22fa36
noncomputable def c1745trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6aa6fa45afdaa980006a76aa65a45afdaa9a6916bf000e5a45a5c003a6916979b5548be749aa98000697000e0009a5c003be91697
noncomputable def c1745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019335604690) c1745trl c1745trr
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457812096325) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x117d009a00b47d229a44b48d22f001200140010000), (unpackWindows 7 3 5 0xd54d53680ed9b5476a80038000), c1745t⟩
theorem c1745tll_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tll.values = true := by
  decide +kernel
theorem c1745tlr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tlr.values = true := by
  decide +kernel
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65606273) c1745tll c1745tlr (by decide +kernel) c1745tll_closed c1745tlr_closed
theorem c1745trl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trl.values = true := by
  decide +kernel
theorem c1745trr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trr.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019335604690) c1745trl c1745trr (by decide +kernel) c1745trl_closed c1745trr_closed
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457812096325) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 15381511547
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dfc340f1f3c7ff100c7c31000003c0cf3f31
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcfce30fcf3f3038f0eff340f20fc8cce
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 15381519547
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37cf1ffc7c0df0c7f31000033c00c40f1
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccceff340f20fc8fce
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 15381599547
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3df0c7f31000033c00c40f1
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fcccefff40f20fc8fce
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 15381447567
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f03c8cce3f3bf31f3c4031000033cf0c7ff1
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 15445447587
noncomputable def c1750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3f380f233380c3f3c7c31fcc433c000003c00c7ff1
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1750t⟩
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  decide +kernel
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 15573447587
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f030cc3f333800e0c38fceffc7f31f3c4031000033cf0c40f2
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 15637447587
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc4f31fcc4cf100c4c3100003000cf3c31
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f0f38fce03c80ce33380c3
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 15765447587
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3f380f233380c3f3c7c31fcc433c000030000c7ff1
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 15829447587
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3f380f233380c3f3c4331fcc4031000033cf0c7ff1
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 15893447587
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbcf1ffc7c31000033c00c7f31
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfc330fc0c30c38cce3f38cc3
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 15957447587
noncomputable def c1756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f030cc3f000ccce3f38303ffc7f31f3c4031000033cf0c40f2
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1756t⟩
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  decide +kernel
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 16213447587
noncomputable def c1757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fccce3038f0e3f3bff1fcc7cf100c400000f033cf0c40f2
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1757t⟩
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  decide +kernel
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 16277447587
noncomputable def c1758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcfce03c8cce03cff31f3c4031000033cf0c7ff1
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1758t⟩
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  decide +kernel
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 16405447587
noncomputable def c1759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f333bff103c8fcefcc7c310cc433c00003c000c7cf1
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  decide +kernel
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 16597447587
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03cccce3f383f3ffc7f31f3c4031000033cf0c40f2
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 15384655207
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3f38c3f03cbff10c34ccefcc7c310cc43c000000c000c7cf1
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 15384671207
noncomputable def c1762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03c8ccef0c400000c430d
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1762t⟩
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  decide +kernel
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 15384695207
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f03c8cce3f3bcf1ffc7c310000031fcc430d
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 15448711207
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc4c31f0c4331c3033c00003000cc00031
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcfce300cf0303c80ceffc430d00c8cce
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 16088711207
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff13037c31fcc7cf1f303fc00003c00fc00031
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcc333cccc3f0038cce3c3403203c8fce
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 15768719207
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcfce03c8cce000fcf1ffc7c310000031fcc430d
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 16408719207
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00ccc3f333830d03c8fcef3c4331fcc403100000c0f0c7ff1
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 15384735207
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2333bc310000cc000c433d
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 15384751207
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccce33cbcf2f338f3dfcf7c3100000310cf40f2
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 15384775207
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f333833d03c8fcef3c4331fcc403100000c0f0c7ff1
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 15768799207
noncomputable def c1771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3f380f233380c3ffc7f31f3c40310000300f0c433d
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1771t⟩
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  decide +kernel
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 16408799207
noncomputable def c1772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f333833d03c8fcef3c4331fcc403100003c0f0c7ff1
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1772t⟩
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  decide +kernel
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 15451847227
noncomputable def c1773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf330cc0f3330cc03030c03333c0c3003c0cc00000c000300030000c
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332f0c8332c0cbff100c8c32fcc73313cc7c31c0c4c310cc7cf1
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1773tll c1773tlr
noncomputable def c1773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cefc380cecc3bc0e0c38f0ec03bcf2003b0f2fcc80f233c8c0e
noncomputable def c1773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3fff0fcc33f0cc3ffc0fc033c0ffcef338fce300ccc3
noncomputable def c1773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1773trl c1773trr
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1773t⟩
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tll.values = true := by
  decide +kernel
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tlr.values = true := by
  decide +kernel
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773trl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trl.values = true := by
  decide +kernel
theorem c1773trr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trr.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1773trl c1773trr (by decide +kernel) c1773trl_closed c1773trr_closed
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 15451847267
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7880004893d9a02d3365cb88000281b36c00169c007b0009a7000000008a0407b01347643eec04d1d90fbb00b47640000000040007b00b4764deec02d1d937bb0134764
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdeec5a664d807b17926badd9c02f24b807b16999363eec5a664d8000269991e000004f24780005332382000e04d3364000004538200009e48e08f6700bc92e
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3807086595289) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdef74ccb76ace58000897000f4ccb76807dd332dda3ef74ccb76b76700055d23d9c00257480038009e46deec5e49aeace58005e463d9c001574b76700095d2
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdd9a02f2d2c003813cb4b3ef69a66d2f7bda699b4b3d9a02f2d2f7bd9699b4b000e9a66d2c07d9699b4bb396000229c0039699b4b3ef65a66d2c07da699b4b
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534487) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081014298298) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x9e00bc4d325a6409a00b4001200140010000), (unpackWindows 13 3 5 0x6f7b3ef603ef7bb1f7601edbb38f676ecd3d9b672c0038000), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3807086595289) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534487) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081014298298) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 15451847287
noncomputable def c1775tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79800058901f0002ede21dc000bb7800000008a0407c017686c000000004019040000100c41800020b30fc017686c
noncomputable def c1775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf882fd4eb20000bf50e080002edba1e000005fa87800000453828320000b6840038176de1c43a05db7840005b74382
noncomputable def c1775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1716242089353) c1775tll c1775tlr
noncomputable def c1775trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20c80000403831e002fd38f882edba767e20bb6e9db106005b7c2c41805fa8f807c5b747c2c3f16dd1f08003800bf4e
noncomputable def c1775trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x831e000a7bcf88000b65b7e20002d96c003817ec53000ebb6f14cf87aedbc537e1ebb6f14f10e817ec53
noncomputable def c1775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534743) c1775trl c1775trr
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2166861156018) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xbf2edb02ec002c0010000), (unpackWindows 12 3 5 0xc43b87e007c3f103e210641f879f0f831f88300038000), c1775t⟩
theorem c1775tll_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tll.values = true := by
  decide +kernel
theorem c1775tlr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tlr.values = true := by
  decide +kernel
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1716242089353) c1775tll c1775tlr (by decide +kernel) c1775tll_closed c1775tlr_closed
theorem c1775trl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775trl.values = true := by
  decide +kernel
theorem c1775trr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775trr.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534743) c1775trl c1775trr (by decide +kernel) c1775trl_closed c1775trr_closed
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2166861156018) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 15451847347
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc7f3130c73cc00c7c31cc333c0c0333000003000c3030cc
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f330cc033c0cfc3333830e0338332ffc403203c8fce
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 15451847367
noncomputable def c1777tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c730cc3333ccc3033c00003000cc0300c
noncomputable def c1777tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbc320cc8f32ffc40323cc7f31f3c4c32
noncomputable def c1777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1777tll c1777tlr
noncomputable def c1777trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f380ce333bcce0c38f0e0038c0ef03bf0e
noncomputable def c1777trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcfc3ff0cc3ffc0ccc3300fc033c0fcc3
noncomputable def c1777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1777trl c1777trr
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1777t⟩
theorem c1777tll_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tll.values = true := by
  decide +kernel
theorem c1777tlr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tlr.values = true := by
  decide +kernel
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1777tll c1777tlr (by decide +kernel) c1777tll_closed c1777tlr_closed
theorem c1777trl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777trl.values = true := by
  decide +kernel
theorem c1777trr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777trr.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1777trl c1777trr (by decide +kernel) c1777trl_closed c1777trr_closed
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 15451847387
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc7f3130c73cc00c7c31cc333c0c0333000003000c3030cc
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f330cc033c0cfc3333830e0338332ffc403203c8fce
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 15451847467
noncomputable def c1779tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xf100000489b3d71000bc4d1b3d7100000281000f6e53347e4000f600009a70000000000228101f762f13ca4801f764f13ca48000f64f299a480000000000100000f62f299a4801f76000bca48000f6001347e4
noncomputable def c1779tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x269991e00000a669991e0000002792382000004d33238200000cd33238200000e533291e000fbe2794cd9000000004538200007e5334cd9b3d714f13c4d10000700134cd9000fb01794cd900000a6652382
noncomputable def c1779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3163781074240721) c1779tll c1779tlr
noncomputable def c1779trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x1ecf4f2995d2000072f24cdda01ecf000095d23d9eb01789e463d9ebe2789e4601ecf2f2995d2000f6e279263e3d9eb00005e4601ecf4f13c92e01ecf000bc92e01ecf2f13c92e000f60179263e0000700009e46
noncomputable def c1779trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x3d9eb017948e73d9ebe27948e70000702699b4b00007a6699b4b000070013cb4b000fb01792b33000fbe2792b330000700002897000072f29996e000074f29996e3d9eb000008a700007e5332b4b
noncomputable def c1779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 31392583130) c1779trl c1779trr
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1296670) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 4 5 0x4f13c2f13c0013c000bc4f2992f299a669902699e279401794e533400134e279201792e5332e27890178900009000050000200000), (unpackWindows 6 4 5 0xfb000f601ecf3d9eb0000700000), c1779t⟩
theorem c1779tll_closed : every (GhostNGram.checkLocal c1779M c1779S 3) c1779tll.values = true := by
  decide +kernel
theorem c1779tlr_closed : every (GhostNGram.checkLocal c1779M c1779S 3) c1779tlr.values = true := by
  decide +kernel
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 3) c1779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3163781074240721) c1779tll c1779tlr (by decide +kernel) c1779tll_closed c1779tlr_closed
theorem c1779trl_closed : every (GhostNGram.checkLocal c1779M c1779S 3) c1779trl.values = true := by
  decide +kernel
theorem c1779trr_closed : every (GhostNGram.checkLocal c1779M c1779S 3) c1779trr.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 3) c1779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 31392583130) c1779trl c1779trr (by decide +kernel) c1779trl_closed c1779trr_closed
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 3) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1296670) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 15451847487
noncomputable def c1780tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3300c03c30303c0c033303cc0030c03c00000000c00033003c300
noncomputable def c1780tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c4fc313c0c7f0310f0c400310c0c4c33c330f3cc3cf0cf33031
noncomputable def c1780tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c1780tlll c1780tllr
noncomputable def c1780tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cb3c323c0cbf032030c800320c0c8f3310ccc73331fccc73032
noncomputable def c1780tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03b300e00038c00ef0038f332fccc83332ff0c80332cccc800f2
noncomputable def c1780tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1780tlrl c1780tlrr
noncomputable def c1780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c1780tll c1780tlr
noncomputable def c1780trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c38330eff038030e30c383c0ecf038cc0efc0380c0ef3038fc0e
noncomputable def c1780trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3333bccce3c33bf0ce0333bc0ce0c33800ce3cc3bf30e3033b30ce
noncomputable def c1780trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1780trll c1780trlr
noncomputable def c1780trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff00c33030f00f3c033f00f30033c00ffccecf338fcce0c00ff003
noncomputable def c1780trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc3c3fcf30cfcc3ff30cf0c3fc30c30c33cc0ff303cc30c3cc3
noncomputable def c1780trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c1780trrl c1780trrr
noncomputable def c1780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1780trl c1780trr
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1780t⟩
theorem c1780tlll_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tlll.values = true := by
  decide +kernel
theorem c1780tllr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tllr.values = true := by
  decide +kernel
theorem c1780tll_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c1780tlll c1780tllr (by decide +kernel) c1780tlll_closed c1780tllr_closed
theorem c1780tlrl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tlrl.values = true := by
  decide +kernel
theorem c1780tlrr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tlrr.values = true := by
  decide +kernel
theorem c1780tlr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1780tlrl c1780tlrr (by decide +kernel) c1780tlrl_closed c1780tlrr_closed
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c1780tll c1780tlr (by decide +kernel) c1780tll_closed c1780tlr_closed
theorem c1780trll_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trll.values = true := by
  decide +kernel
theorem c1780trlr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trlr.values = true := by
  decide +kernel
theorem c1780trl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1780trll c1780trlr (by decide +kernel) c1780trll_closed c1780trlr_closed
theorem c1780trrl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trrl.values = true := by
  decide +kernel
theorem c1780trrr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trrr.values = true := by
  decide +kernel
theorem c1780trr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c1780trrl c1780trrr (by decide +kernel) c1780trrl_closed c1780trrr_closed
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1780trl c1780trr (by decide +kernel) c1780trl_closed c1780trr_closed
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 15451847547
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c7f3133c7c3100c4c313cc70fcc0f333cc300000c003300cf033fc
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3f0cc3f3c0cfce300ccc3333830e0338332ffc403203c83ce
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 15451847567
noncomputable def c1782tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303133cf00031330f0cfc0300f0c33c33300cf0030300cc0000000c00030c00c3c0
noncomputable def c1782tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc7fff1fc3c4ff31ffcc7fcf1fccc433313ccc4fc31fc0c43c31ff0c43f31
noncomputable def c1782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1782tll c1782tlr
noncomputable def c1782trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33383cce0c3383f0e00338f0ce00c383cf20303800f2030c803320c3c8330e
noncomputable def c1782trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfcff3f0f0fc303f3c0fcfc3f0c30c33030fc0c30033cf38ffce0f00c3cc3
noncomputable def c1782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c1782trl c1782trr
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1782t⟩
theorem c1782tll_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tll.values = true := by
  decide +kernel
theorem c1782tlr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tlr.values = true := by
  decide +kernel
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1782tll c1782tlr (by decide +kernel) c1782tll_closed c1782tlr_closed
theorem c1782trl_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782trl.values = true := by
  decide +kernel
theorem c1782trr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782trr.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c1782trl c1782trr (by decide +kernel) c1782trl_closed c1782trr_closed
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 15451847587
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc7f3130c73fc00c7c31ccf33c0c0f33000003000c3030fc
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f330cc033c0cfc3333830e0338332ffc403203c8fce
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 15515855207
noncomputable def c1784tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7a4e789c13dda0009ea407a09f89c101e8f9e2704076800048900000000402ed5000010000000008a04f768000525
noncomputable def c1784tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f1081e00018840e0800027103820000fc42078f76ce739e13dda013e784f7689f39e13ddaf9ce7840000045382
noncomputable def c1784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32749165025) c1784tll c1784tlr
noncomputable def c1784trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x389f885e000e04cef48003bf13bd2000f3c4ef4807bbe73c36000e00270d807b804fc3601ee27cf0d807bce73c36
noncomputable def c1784trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7bce786cf01ee0025b3c07b89f86cf01eef9e1b3c003cf10a43000f39e21780038002697000efc4290c0038138a43
noncomputable def c1784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005029470) c1784trl c1784trr
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1280030) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4e787cf027e009c4e737ce627ce7883f10009e00240010000), (unpackWindows 4 3 5 0x1ee7bb40038000), c1784t⟩
theorem c1784tll_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tll.values = true := by
  decide +kernel
theorem c1784tlr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tlr.values = true := by
  decide +kernel
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32749165025) c1784tll c1784tlr (by decide +kernel) c1784tll_closed c1784tlr_closed
theorem c1784trl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784trl.values = true := by
  decide +kernel
theorem c1784trr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784trr.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005029470) c1784trl c1784trr (by decide +kernel) c1784trl_closed c1784trr_closed
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1280030) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 15515935207
noncomputable def c1785t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff0cc0c303f00c3800f20cfc830cefc0f4c0f13c0f4003100003f0003c0c40c32
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1785t⟩
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785t.values = true := by
  decide +kernel
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 15579847207
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c8fc32ff0c800f2030c83c320000000313c0c73c32
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fcf303fcc0c303f0c33b30ce00c38c30ef0c383303
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
