import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c1700M : Machine 4 := unpackMachine4 771055327
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccccd03c80310000c00c03000d
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 774255347
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333340f20338031000000cc030c31
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 777455347
noncomputable def c1702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333340f20338c31000300c00c400d
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1702t⟩
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  decide +kernel
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 780655347
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc00e00c80f20338c31303700c000300000c4ccd
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 790255347
noncomputable def c1704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccd03c80cecc300310000300c030c31
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1704t⟩
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  decide +kernel
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 793455347
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccd03c80ce00c4c31000300ccc30331
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 796655347
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c730c00c70c00003000cc0300c
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ce03cc3323034f0d33340f2
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 799855347
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc403130c70cc000300ccc333cc
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce0ccc0f23fc4ccd3f340ce
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 806255347
noncomputable def c1708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccd03c80fe00c4c31000300c303000d
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1708t⟩
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  decide +kernel
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 809455347
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccd03c80fe00c4c310003000c030c0d
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 822255347
noncomputable def c1710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303c80fe33343313cc4fcd00c70cccf3300c00003c0cc30c31
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1710t⟩
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  decide +kernel
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 825455347
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc80fe3f343f133340f230c73cc00c730c000300cc330f31
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 828655347
noncomputable def c1712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83f303c8ccd3f343f230c73cc00c730c000300cc330f31
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1712t⟩
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  decide +kernel
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 831855347
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f203f8c31000300c00c4ccd
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 3331055367
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f20fcc00d000300c00c4ccd
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 8451055367
noncomputable def c1715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3203c83f3cc300310000300c030ccd
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1715t⟩
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  decide +kernel
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 9731055367
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3203c83f300c4331000300ccc30ccd
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 21251055367
noncomputable def c1717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03c83f330c8ccd3f34f3200c70cccf3300c00003c0cc30331
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1717t⟩
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  decide +kernel
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 22531055367
noncomputable def c1718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fc83f33cc8fcd30c80f20fc73cc00c730c000300cc330ccd
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1718t⟩
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  decide +kernel
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 23811055367
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ff03c8c323cc83f233373cc00c730c000300cc330fcd
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 25091055367
noncomputable def c1720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f20fccccd000300c00c4c32
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1720t⟩
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  decide +kernel
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 774255387
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c8cce30cfc31000300c00c4ccd
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 780655387
noncomputable def c1722tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc037300dcc0c4f031fc0c40031c00c4c00c00000c000f00303031
noncomputable def c1722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0038c00e303cbc0f20003b0032003cbf0cdcc334f0cd000cb00f2
noncomputable def c1722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1722tll c1722tlr
noncomputable def c1722trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff033fc3383033cc0cc30cecc338c0ce0033b00cef0338f0ce
noncomputable def c1722trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcfc3f30cfcf33f300fcf03f3c03ccc0f3f03ccc3f3
noncomputable def c1722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1722trl c1722trr
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1722t⟩
theorem c1722tll_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tll.values = true := by
  decide +kernel
theorem c1722tlr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tlr.values = true := by
  decide +kernel
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1722tll c1722tlr (by decide +kernel) c1722tll_closed c1722tlr_closed
theorem c1722trl_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722trl.values = true := by
  decide +kernel
theorem c1722trr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722trr.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1722trl c1722trr (by decide +kernel) c1722trl_closed c1722trr_closed
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 790255387
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c430c0000300c03330c
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03330cc0cefcc4ccd03c8cce
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 793455387
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc3f303c830d3334cce0cc4031f0c700c00000c0cc33f31
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 796655387
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc403130c7c31c30300c0003000cc0330c
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc0ce3338c330cc80f23c34ccd00c830e
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 809455387
noncomputable def c1726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc33f0cccfe03c80fef3fbc0df0c4c0d00c4000c00300c30c4ccd
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1726t⟩
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  decide +kernel
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 822255387
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc4cf100c7c310cc70cc0f3300c00003c0cc333cc
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f33ff8c330ccc0f233f8ccd3fc7ff13f343fe
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 825455387
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff1f0c4cf1f3c43cccf300cc000300cc330031
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f33ff8c330ccc3f233f8fcd33343cd03c83fe
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 828655387
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0c7cf1ffc73cc000300cc330031
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc333ccc3fe03c83f233f8ffe
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 3331055427
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc334031c0c403c0000c00c0f000d
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fff30f3f3cf0fcf3f3c3c8cf2f3c8ff3
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 8451055427
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330f30f00cfc00c03cc30033c00000030000cc0000f00
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c00f20c3c803f330034cc0d300c40c31330c430cd
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 9731055427
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4cf3c000c4c031c0f0333c0000030000cc000c03c
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c0cf20f3c803f30f33400f230034cf0d0c33430f2
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 16131055427
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb00d3337ccd00c70310000c00c0f000d
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff333cbcf20fcfff3
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 21251055427
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc4c031cff00c03c33cf333c003f033000000030000c0f030fc0
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f300ffc30f2033c83cf20c3343ccd33cc4c00d33c3400f2
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 774255447
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc33400f2cc33730310c334f0cdc00c7c03c000c7003c00000003c300f03031
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfccc3f3f0fcf33f300fccc0cef033800ce303cbc0f2c033b03f3
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 777455447
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc33400f20c33730cd3c3370031cc0c7c03c00000c03c000c7000d
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3f0fcc33f3ccfcc03f3c0fccc0ce303cbc0f2f0338c3f3
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 780655447
noncomputable def c1737tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c700310c0c7c03c00000c000300f00031
noncomputable def c1737tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c800f2c03cbf0cd0c33730cd3c3340032
noncomputable def c1737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1737tll c1737tlr
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfcf33f33cfcfc3f3c0fccc3f30cfcf00f3f033800f3c0338000ec003800ce3033803f3
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1737t⟩
theorem c1737tll_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737tll.values = true := by
  decide +kernel
theorem c1737tlr_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737tlr.values = true := by
  decide +kernel
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1737tll c1737tlr (by decide +kernel) c1737tll_closed c1737tlr_closed
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 790255447
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c73331cc0c4cf3c000c40c31330f03f00300f0330000000030003c00c33c
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfce00fccccce003c8c0ce30f380c0d0c33733f1cc3c73cf1cffc43ccd
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 793455447
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f1cf3c403310ccc43f3133cf0003100000c03c30cf33031
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc0cce30f38cfce003c80cf2cffc430cd0f334c0ce
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 806255447
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c40031cc0c4f03c00000c03ccc0f3f03c
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf0fefc3f830fe0c33400f2303fb30fe
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 809455447
noncomputable def c1741t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fe00fcc00f2cc03430cd003f83031cc0c4c03c00000c000000c4300d
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1741t⟩
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741t.values = true := by
  decide +kernel
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 822255447
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4cf3c000c7303103f003fc00000003c00cf00c03c
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3033c8c0fe33ff83ccdcffc40f0d0c33400f2
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 825455447
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff103fc43ff10cfc7303100fc733f1000c4c3fc33ff0c03c00000c000303f03031
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff303ff800fe303f8cffe003c83fcdcff3433cd0c33730cdccf340ff2
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 831855447
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f30cfccf3f3f03f800f2303f803f33c33730310c337c03c00000c03c000c7f0cd
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 2051055467
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c800f2fc33730cd3c3343032c00c7c03c000c7003c00000003c300f030cd
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf0033cf3f3fcfcf00cf0cfccc3f3f0fcc03f3303cbc0f2c0fcf33f3
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 3331055467
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c80f2c334ccdf337031003703c000003c00c40cd
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3cff3ffcc3f333cbcf2cfcc0cf
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 8451055467
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3343ccd030c4cf3c000c40c0d330f03f00300f0330000000030003c00c33c
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cfcffc803f33333f30f2cf3cb3f32cf0cb3332003cb33f2
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 14851055467
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c800310c334f03c00000c03ccc0f3f03c
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ff30ff3c3fcc0fffc0c800f200fcc30ff
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 21251055467
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c34cf3c000c40f3103f003fc00000003c00cf00c03c
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfffcffc803f3303fc0cf20f3373032003cb33f2
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 25091055467
noncomputable def c1750t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0fffcfccc0ff0cfcc00f200fccf3f3fc33430cd3c337c03c00000c03c000c73032
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1750t⟩
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750t.values = true := by
  decide +kernel
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 774255487
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc30cecc33b30333c0c430cd00000c03c000c400f2
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 780655487
noncomputable def c1752tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0343031cc0c4f031f00f0003100000c000300f30031
noncomputable def c1752tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c800f2c03c8c0f2fc33400320c33730cd3c3370032
noncomputable def c1752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1752tll c1752tlr
noncomputable def c1752trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc30cecc33b3033c0338c0cec0038c00e0033bc0ce
noncomputable def c1752trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc33f3ccfccf3f3c0fccc3f3303cfc0f300fcfc3f3
noncomputable def c1752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1752trl c1752trr
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1752t⟩
theorem c1752tll_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tll.values = true := by
  decide +kernel
theorem c1752tlr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tlr.values = true := by
  decide +kernel
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1752tll c1752tlr (by decide +kernel) c1752tll_closed c1752tlr_closed
theorem c1752trl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trl.values = true := by
  decide +kernel
theorem c1752trr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trr.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1752trl c1752trr (by decide +kernel) c1752trl_closed c1752trr_closed
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 790255487
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc30f3cc3cf30ce003c830cecc0ccf00d000c4f03100cf00000f0000c03c30cf030cd
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 806255487
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3033fc0ccf0fe0c3fb30fefc3f830cd3c0c7f031fc0f00000300f0f03c000c400f2
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 809455487
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc03f3003c830fecc3f8f0313c034c03c00003c000000c430cd
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 771055527
noncomputable def c1756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fcc3310c34ccdc0f333c00000c03300031
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1756t⟩
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  decide +kernel
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 774255547
noncomputable def c1757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3f20f38fcd3fc4ccd03c8cf1cff0031c3f0000c0f00fc0ff03f1
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1757t⟩
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  decide +kernel
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 777455547
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c73fc00c40f103f30fc000003cc0f03fc
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c83f20f383cd3fc40cd3334fcd
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 780655547
noncomputable def c1759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f380f3003803203c80ce3034c3133c703c000300000c4ccd
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  decide +kernel
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 790255547
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383f33f34ff133340f200c70fccff303c0000300ccf0cf1
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 793455547
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383f33f34ff133340f20cc73fc00c733c000303cc3f0cf1
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 796655547
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31c3f33fc00c73c0c0f33000003000c30333c
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc0f203383ce3334fcd3fc4c0d3c34332
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 799855547
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330fcc0f23334fcd0f3803133c70fc000303ccff0ff1
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 806255547
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff33fc3ff30fc000303c03f0cfc
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c83f20ff83cd0fc4ff13334fcd
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 809455547
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f20ff8cf1000303c00c4ccd
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 822255547
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303c83fe3334cf13fc4fcd00c70fccff303c00003c0ccf0331
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 825455547
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f303c8ccd3f343f20fc403133c70fc000303ccff0ff1
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 828655547
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fcc0f23334fcd0fc803133c70fc000303ccff0ff1
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 831855547
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f33334fcd03c803133c70fc000303ccff0ff1
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 2051055567
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc83f333c8fcd03c83f200c43fccff00fc000303cc3f0ccd
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 3331055567
noncomputable def c1771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f233c83f300c40cd000003cc0f0ccd
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1771t⟩
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  decide +kernel
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 8451055567
noncomputable def c1772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf33c8fcd03c8ff200c70fccff303c0000300ccf0ccd
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1772t⟩
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  decide +kernel
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 9731055567
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf33c8fcd03c8ff20cc73fc00c733c000303cc3f0ccd
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 16131055567
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf20fccccd000303c00c40f2
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 21251055567
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fc83f303c8ccd3f34cf200c70fccff303c00003c0ccf0331
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 22531055567
noncomputable def c1776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff0fc80f233c8ff233340310fc70fc000303ccff0fcd
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1776t⟩
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  decide +kernel
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 23811055567
noncomputable def c1777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffc3f203c8cf23fc803133370fc000303ccff0fcd
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1777t⟩
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  decide +kernel
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 25091055567
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff03c8cf23fc803133370fc000303ccff0fcd
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 774255587
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d30c7c31303703c000300000f0031
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cfcce03c80ce33380f3
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 780655587
noncomputable def c1780tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300dcc034f0310c0c73031fc0c7c03c000c7c00000000c000300f30031
noncomputable def c1780tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c8000e003cb00f2303cbf0cd000cb30cdfc03430cd3c3370032
noncomputable def c1780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1780tll c1780tlr
noncomputable def c1780trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f3303cff0cecc338f0ce003ccc0cef033800ce3003bc00ec033830ce
noncomputable def c1780trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3f0fcc33f3ccfcc03f3c0fccf0f30c3cf30f3fc3ccc3f3
noncomputable def c1780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c1780trl c1780trr
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1780t⟩
theorem c1780tll_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tll.values = true := by
  decide +kernel
theorem c1780tlr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tlr.values = true := by
  decide +kernel
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1780tll c1780tlr (by decide +kernel) c1780tll_closed c1780tlr_closed
theorem c1780trl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trl.values = true := by
  decide +kernel
theorem c1780trr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trr.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c1780trl c1780trr (by decide +kernel) c1780trl_closed c1780trr_closed
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 790255587
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c400313c0c4033c300f0cc3c30cf0ccc030303c0c000c000000f0003cc00f0c03ccc0
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc0cf30f3cc3cce0c3380cce0c3cc3ccd3cc3430cd3f03433313ccc4f00d0cc3400f2
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 793455587
noncomputable def c1782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f3100c4c31f0c70c0c0f33000003000030333c
noncomputable def c1782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cc3f3333bcce33ccccd03c8f0df03430dfc340ce
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1782t⟩
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tl.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tr.values = true := by
  decide +kernel
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 796655587
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334f0dfc34c0d3cc7f31f034c31ccf0031c300000c003300c0f3c31
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333cfcf3f3380ce33380f33c3bc0e0c3800e0cc80f2303bf0e
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 809455587
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccf3f3cccfe03c80fef3fbc0df0c4c0d00c4000c00303c30c4ccd
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 825455587
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3337c3100c4c310fc70fc0ff303c000300003f33fc
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcfcf3f3f8cf30fcc3f203fbfcd0f34fcd03c8cfe
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 828655587
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff34ccdf0c7c0df3373fc00c703c0003000c3f0c31
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fcc3fe3ff8cfe0fc80fef3fbffe
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 771063207
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f30cfccf3f3f03c800f2303c803f33c337c00d0c337003100000003130037f0cd
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 3334271207
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbccd03cb0f203370cd0000031c0c4ccd
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff3003b00e0fcfff3
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 8454271207
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ccc0e00fcc30f20c33400f2300380c31000c4c03103c000000c00030c00c3c00cc31
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 9734271207
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3340f3133cc40031000030000c0f00c031
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ccf0e00fcc3cf2003c830f2033c8c00e
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 16134271207
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8ccd0000031c0c7ccd
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 21254271207
noncomputable def c1792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf31000c4c03103cc40fc0000030000c0f030fc0
noncomputable def c1792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30038cf0e00fcc0cf20f33400f20c3c83cf2
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1792t⟩
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tl.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tr.values = true := by
  decide +kernel
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 777471207
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f30cfccf3f3f003bc0f23003803f3003c8f0cdfc33700310000000310c334c0f2
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 2063871207
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f23003b00f2fc33400f2303c830cdcc33700310000000310c0c4f0cd
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcc000f0cfcf33f33cfcf03f330fcf00330033b00ce00fcfc3f3
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 8463871207
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2651752ec64c5d2f1ee900120116474004e84591d02640752ec64c5800028100000008a05326000ea60000000004000005e3a1004c9978ba9800004742281
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x14bc749e4cc52f17774c98000162d3265e3a58b93300001c5d3265e3dc2e0012ea5e32809947426160001a114e0809900026164c9800170b800008a7483
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbc74ea5e2ea01d4a5e378b80076845008b1d080010000), (unpackWindows 4 3 5 0x26499300048000), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 14863871207
noncomputable def c1796tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc037000d0c034f00dc00c43031000003000000c4000d
noncomputable def c1796tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2f00c800f2c03c80032cc334f0cdfc334c032
noncomputable def c1796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1796tll c1796tlr
noncomputable def c1796trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cf00f30c3cf30f3c033b00333003bc00e0033800f3
noncomputable def c1796trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccfccf3f3fcfcfc3f300fcf03f330fcc33f3
noncomputable def c1796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c1796trl c1796trr
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1796t⟩
theorem c1796tll_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tll.values = true := by
  decide +kernel
theorem c1796tlr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tlr.values = true := by
  decide +kernel
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1796tll c1796tlr (by decide +kernel) c1796tll_closed c1796tlr_closed
theorem c1796trl_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trl.values = true := by
  decide +kernel
theorem c1796trr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796trr.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c1796trl c1796trr (by decide +kernel) c1796trl_closed c1796trr_closed
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 21263871207
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x21470250c2d86d381f5430b60f611810095003d86cc400090021541d00025f0855074025460f61b310000000021404950c3d83d87050c2c00001404c2e03d83d858000000000080000006d37c20025430000f61c000004df08501
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xb81660f60f6f50c7183d83d1cb81600f60f6f0000186d37c9c950c6d37cb0b50c7000003c5d431c00f60f47000002147240cc2e03d86d64e00024f61b4d48950c00015c2e009500002305802544df08c1625430f61170b8950c00000b0b
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2082555650) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x6d37cf61b60f6003d861b4cf60f0003df0850021537c2000080000), (unpackWindows 6 3 6 0x30b80025425431430b000240000), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2082555650) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 790271207
noncomputable def c1798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccf3f3cf00ec0c80f203ccccd3037c0d00c40003003c000034032
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1798t⟩
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  decide +kernel
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 793471207
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf00ecc380ce0cc4ccd000003130c40f2
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 8476671207
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f00ecc383f33334c32000030000c40f2
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 21276671207
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf383f3cc380f2c03b0ce30c8ccd3f3403100003c00cc4f32
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 2079871207
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc30f333b00ecc38c333334331fcc403100000c0f0c40f2
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 8479871207
noncomputable def c1803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc30fcc38cce30ccccd03cbc310000031fcc700e
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1803t⟩
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  decide +kernel
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 21279871207
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc33f333b00ecc38c333334331fcc403100000c0f0c40f2
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 806271207
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300323c037f00d0c334c00d000033000000c7300d
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cc3ccf0f3fc3ccc0f3f00c800f2300f830f3
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 8492671207
noncomputable def c1806tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0340c0d0f037f3000000033003cc000031
noncomputable def c1806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccbf0cdcc0c830cd0cc34f30dfcc34f0cd
noncomputable def c1806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261133) c1806tll c1806tlr
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033ff3f33033c33f3ff3cc03f33cfcc3cf3f00f80cf3f03cbc332003c8c0f2300f8fcf3
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1806t⟩
theorem c1806tll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tll.values = true := by
  decide +kernel
theorem c1806tlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlr.values = true := by
  decide +kernel
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261133) c1806tll c1806tlr (by decide +kernel) c1806tll_closed c1806tlr_closed
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 2095871207
noncomputable def c1807t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf00f0c3fb30fecc0cc30cd003c8003100003c0003c0c4c03e
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c1807t⟩
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807t.values = true := by
  decide +kernel
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 14895871207
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cbf00d0c334f03100003f000000c4f00d
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0fff0f300fcf3033300f830fecc3f8f0f3
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 822271207
noncomputable def c1809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f2c0f830d0000cc000c4ccd
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1809t⟩
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  decide +kernel
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 825471207
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83f3c3f83f2c0f83fe3f34ff13334cf100000310fc40f2
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 8508671207
noncomputable def c1811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cfc3fb03eccfb3fe33c8fcd03c803100003003334ff2
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1811t⟩
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  decide +kernel
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 21308671207
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcff83f3ccf8ff2c0fb0fe03c8ccd3f3403100003c00cc4cf2
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 2051079227
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8ccdf3340f2c330031000000c0333031
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf3fcfff3f3c83f3cfcf00f
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 2051079287
noncomputable def c1814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbccd03cb0f200c703100000ccc330ccd
noncomputable def c1814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfffcc00f0fcf3f33fcf00f
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1814t⟩
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tl.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tr.values = true := by
  decide +kernel
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 2051079327
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c400cc000c40300000030000c30030300
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cc00f3303c30f2330c430cd003c803f3
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 2051079347
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc40031300c40331c330000cc000030000c03000ccc
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf00fccc00f30c3c0cf20f33400f20c3c83cf2
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 2051079527
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc40031300c40f31c0f0000fc00003000000f000cfc
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf00fccc00f33c3c0cf20f33400f20c3c83cf2
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 2051079547
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc4c3f103fc4c0f1000c4c03100fc40ffc00ff303fc003f00000c0003003cc03f30ffc
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf30f3c0fcf3033c0ff33003c03cf0ffc833f203fc800f20cf343fcd0c3c803f3
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 2051079567
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf203cb0f23f34ccdf337fcd00c43fccff00fc000003cc3f3031
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3f00fc33f3cf3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 2051079587
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbccd03cb0f200c703100000fcc3f0ccd
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fff30fcf3f33fcf00f
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 3331079207
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbccd03cb0f203370cd0000031c0c4ccd
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfffcc00f0fcf3f33fcf00f
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
