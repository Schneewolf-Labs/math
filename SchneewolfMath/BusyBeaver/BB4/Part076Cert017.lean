import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c1736M : Machine 4 := unpackMachine4 1115399447
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30d3c0340c0d3cfc4f0f1033c4fff1000c430fc0f3f03f000000033000c0f0f031
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff3f33cfc3f303ccfc03300ccfc0f30cf380f0e0c33803f2030c800f200c383fce
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 1179399447
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c7c31fcc4c3c0000c003c00f3c
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfce00cc30e003403203c8cce
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 1243399447
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7c31fcc7cf130f0f3c0000c003c00031
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303cccce00c80f20c38fce
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 91439447
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f313cf0031f0c4f000000c000c00c3c
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccce3f380f2ffc400d00c830e
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 155439447
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc4c3c0000c003c00f3c
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccce3f380f2ffc400d00c830e
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 219439447
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4f3c00c7c313300fc00000c003c00c3c
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30e3338fce00c8332ffc400d0c340f2
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 411439447
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c4c3c0000c003c00f3c
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccce3f380f2ffc400d00c830e
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 475439447
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c4c3c0000c003c00f3c
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccce3f380f2ffc400d00c830e
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 539439447
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c4c3c0000c003c00f3c
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccce3f380f2ffc400d00c830e
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 603439447
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c4c3c0000c003c00f3c
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccce3f380f2ffc400d00c830e
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 731439447
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c4c3c0000c003c00f3c
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccce3f380f2ffc400d00c830e
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 795439447
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f3100c4c31f0c4fc030f0f000000c003300f3c
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce00cc30e0338cce00c8332ffc400d0c340f2
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 1051439447
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313cf0031f0c40c00000c003c00c3c
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c38cce3f38032f3c7ff100340f2
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 1179439447
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c4c3c0000c003c00f3c
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccce3f380f2ffc400d00c830e
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 1243439447
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c7c31fcc4c3c0000c003c00f3c
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f3803303cc30e003403203c8cce
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 91479447
noncomputable def c1751tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00fc000cc00f3000300000000c000f0000f000
noncomputable def c1751tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0303f300303003300ff000c300f0c00f300
noncomputable def c1751tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64512) c1751tllll c1751tlllr
noncomputable def c1751tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf00fcc0ff303ccc03c303f0c0333003cc0
noncomputable def c1751tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf03c3c30cf0cc3c300f3c03c0c0f3cc3c
noncomputable def c1751tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259008) c1751tllrl c1751tllrr
noncomputable def c1751tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c1751tlll c1751tllr
noncomputable def c1751tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc31fc0c43c31cf0c73031f33f000310c0c4f031
noncomputable def c1751tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f73cf1000f7f3310ccc733313ccc730f1
noncomputable def c1751tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c1751tlrll c1751tlrlr
noncomputable def c1751tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf4fc3dff0f43c3d3c0f7f03d030f73c3d
noncomputable def c1751tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8ff3dffcf43f3dcccf4f33dfccf73f3d
noncomputable def c1751tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1751tlrrl c1751tlrrr
noncomputable def c1751tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1751tlrl c1751tlrr
noncomputable def c1751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c1751tll c1751tlr
noncomputable def c1751trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332cf0c8fc32ff0c80c32cc0c8f032fc0c83c32
noncomputable def c1751trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c8ff32ffcc83f32cccc8f332fcccb3f32
noncomputable def c1751trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1751trlll c1751trllr
noncomputable def c1751trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303bf00e0303b300e3003bc00e0c038f00e
noncomputable def c1751trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc38c30ef0c3bfc0e0f03b3c0e3f038030e
noncomputable def c1751trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248846) c1751trlrl c1751trlrr
noncomputable def c1751trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1751trll c1751trlr
noncomputable def c1751trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33830cecc338c0ce3cc3bf30e0033bc0ce
noncomputable def c1751trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f38fcceff3383cce03338cccef333b3cce
noncomputable def c1751trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1751trrll c1751trrlr
noncomputable def c1751trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0ffc030cc0c3c030c00cf003fc00cfc03
noncomputable def c1751trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0ffcc33cf0c3cc30c30cf0c3fc30cfcc3
noncomputable def c1751trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258819) c1751trrrl c1751trrrr
noncomputable def c1751trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c1751trrl c1751trrr
noncomputable def c1751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1751trl c1751trr
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1751t⟩
theorem c1751tllll_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tllll.values = true := by
  decide +kernel
theorem c1751tlllr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlllr.values = true := by
  decide +kernel
theorem c1751tlll_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64512) c1751tllll c1751tlllr (by decide +kernel) c1751tllll_closed c1751tlllr_closed
theorem c1751tllrl_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tllrl.values = true := by
  decide +kernel
theorem c1751tllrr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tllrr.values = true := by
  decide +kernel
theorem c1751tllr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259008) c1751tllrl c1751tllrr (by decide +kernel) c1751tllrl_closed c1751tllrr_closed
theorem c1751tll_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c1751tlll c1751tllr (by decide +kernel) c1751tlll_closed c1751tllr_closed
theorem c1751tlrll_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlrll.values = true := by
  decide +kernel
theorem c1751tlrlr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlrlr.values = true := by
  decide +kernel
theorem c1751tlrl_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c1751tlrll c1751tlrlr (by decide +kernel) c1751tlrll_closed c1751tlrlr_closed
theorem c1751tlrrl_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlrrl.values = true := by
  decide +kernel
theorem c1751tlrrr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlrrr.values = true := by
  decide +kernel
theorem c1751tlrr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1751tlrrl c1751tlrrr (by decide +kernel) c1751tlrrl_closed c1751tlrrr_closed
theorem c1751tlr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1751tlrl c1751tlrr (by decide +kernel) c1751tlrl_closed c1751tlrr_closed
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c1751tll c1751tlr (by decide +kernel) c1751tll_closed c1751tlr_closed
theorem c1751trlll_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trlll.values = true := by
  decide +kernel
theorem c1751trllr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trllr.values = true := by
  decide +kernel
theorem c1751trll_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1751trlll c1751trllr (by decide +kernel) c1751trlll_closed c1751trllr_closed
theorem c1751trlrl_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trlrl.values = true := by
  decide +kernel
theorem c1751trlrr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trlrr.values = true := by
  decide +kernel
theorem c1751trlr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248846) c1751trlrl c1751trlrr (by decide +kernel) c1751trlrl_closed c1751trlrr_closed
theorem c1751trl_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1751trll c1751trlr (by decide +kernel) c1751trll_closed c1751trlr_closed
theorem c1751trrll_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trrll.values = true := by
  decide +kernel
theorem c1751trrlr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trrlr.values = true := by
  decide +kernel
theorem c1751trrl_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1751trrll c1751trrlr (by decide +kernel) c1751trrll_closed c1751trrlr_closed
theorem c1751trrrl_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trrrl.values = true := by
  decide +kernel
theorem c1751trrrr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trrrr.values = true := by
  decide +kernel
theorem c1751trrr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258819) c1751trrrl c1751trrrr (by decide +kernel) c1751trrrl_closed c1751trrrr_closed
theorem c1751trr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c1751trrl c1751trrr (by decide +kernel) c1751trrl_closed c1751trrr_closed
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1751trl c1751trr (by decide +kernel) c1751trl_closed c1751trr_closed
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 155479447
noncomputable def c1752tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x27f8800028105ffdeba3d2334000028105fe5eba3d017f80ae8f405ff8a3a3d017fd3ae8f4000e05bb580003d1d8d50000fd76354000380028940000000040233f8000894000e576354017f800b8f4
noncomputable def c1752tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17617aeee105d802bbb84176628eee1bfe34ef7ae6ff8e29deb9bfe25ef7ae6ff8f7bdeb9bfe2ec53ae6ff88005eb905d8002fae40003b1ab9d01e200016240002ddab9dbfe200026b6ff880bdeb9
noncomputable def c1752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1752tll c1752tlr
noncomputable def c1752trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17fe29d74605feec51d1817f80bd7468cfe0015d1800bd1ddfb2002fd777ec8003800b746002e05f7ec8000016ec1efc660017e880003b1438205d9debbb8400000453820000b760e0800b95ddfb2
noncomputable def c1752trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xbf5d866b002e57619ac00bd1d866bfc66000100c00bd3aec7e002fdebb1f800b816e66b002f8a3b1f800075d8a5efc6602bb1faff895d8a4e05ff4ef5d1817ff7bd7460001476297800b97aec7e
noncomputable def c1752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102969890630) c1752trl c1752trr
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100482608865) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1def69de97bdc53a02f7aec51d82bb0ec53bd753ae2f5d8a380b700ae001600140010000), (unpackWindows 7 3 5 0xbfe33f8017fc677fc40038000), c1752t⟩
theorem c1752tll_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tll.values = true := by
  decide +kernel
theorem c1752tlr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tlr.values = true := by
  decide +kernel
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1752tll c1752tlr (by decide +kernel) c1752tll_closed c1752tlr_closed
theorem c1752trl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trl.values = true := by
  decide +kernel
theorem c1752trr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trr.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102969890630) c1752trl c1752trr (by decide +kernel) c1752trl_closed c1752trr_closed
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100482608865) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 219479447
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f40c32cf0f40c3d0f0f4fc3d000c4303ccc0f0f300000003300fcc00f031
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc0ff303cc33bc30e0c338330300c38c0f2f03cbfc32cf0c8fc32003c8c30e
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 731479447
noncomputable def c1754tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfa842d00135ea10b4004d70842d02795c210b40ce570842d033958005b3004d60026cc000380027940000000040339580007949e560001e90003c210b40
noncomputable def c1754tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x279580acb68ce5602b2da2795959ab40ce56566ad00003812cb509e56cd42d03395b350b40ce57a842d00003b350b4004d6cd42d00135959ab40
noncomputable def c1754tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2720301910848) c1754tlll c1754tllr
noncomputable def c1754tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xce72565b2b4009c216cad002604db2b413c9596cad9e72565b2b40006a1699d9e7202db2b4000259699d00000008a0407780004890001085a67739c80b6cad
noncomputable def c1754tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339cb356cad00000114e08009b356cad04f2cd5b2b679cb356cad04f3a85b2b679cea16cad9e73085b2b739cc216cad0027a85b2b739cea16cad
noncomputable def c1754tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85029121197) c1754tlrl c1754tlrr
noncomputable def c1754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3485231743617) c1754tll c1754tlr
noncomputable def c1754trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a842138000335084ece5600158f8003800963e0001084213a79c80acd2ece7202b34b8000012ca1e0001a840e08000259438204f202b34ba795800563e
noncomputable def c1754trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x279cb350866ce72cd4219b39cea108660026cd4219813cb3508660027a84219813cea1086604f3084219a79cc210866ce73084219a79cea10866
noncomputable def c1754trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2619410534) c1754trll c1754trlr
noncomputable def c1754trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13cc2105db9e73084176f39c80ac5db002604b176c009c2105dbce72001576c13c80095db04f2566a19a79c959a866ce72566a19a79c80ac5db
noncomputable def c1754trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x279c959a5dbce72566976e79cb3505dbce72cd4176c13c959a5dbce73a84176c009b3505db0027a84176c13cea105db9e73a84176c13cb3505db
noncomputable def c1754trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546772735451) c1754trrl c1754trrr
noncomputable def c1754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2572789862) c1754trl c1754trr
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69272450) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xacd3350d421084009600ac001200140010000), (unpackWindows 8 3 5 0xce733ce413c8013ce573cac0038000), c1754t⟩
theorem c1754tlll_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tlll.values = true := by
  decide +kernel
theorem c1754tllr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tllr.values = true := by
  decide +kernel
theorem c1754tll_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2720301910848) c1754tlll c1754tllr (by decide +kernel) c1754tlll_closed c1754tllr_closed
theorem c1754tlrl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tlrl.values = true := by
  decide +kernel
theorem c1754tlrr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tlrr.values = true := by
  decide +kernel
theorem c1754tlr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85029121197) c1754tlrl c1754tlrr (by decide +kernel) c1754tlrl_closed c1754tlrr_closed
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3485231743617) c1754tll c1754tlr (by decide +kernel) c1754tll_closed c1754tlr_closed
theorem c1754trll_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754trll.values = true := by
  decide +kernel
theorem c1754trlr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754trlr.values = true := by
  decide +kernel
theorem c1754trl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2619410534) c1754trll c1754trlr (by decide +kernel) c1754trll_closed c1754trlr_closed
theorem c1754trrl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754trrl.values = true := by
  decide +kernel
theorem c1754trrr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754trrr.values = true := by
  decide +kernel
theorem c1754trr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546772735451) c1754trrl c1754trrr (by decide +kernel) c1754trrl_closed c1754trrr_closed
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2572789862) c1754trl c1754trr (by decide +kernel) c1754trl_closed c1754trr_closed
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69272450) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 795479447
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c7c31fcc4c3c0000c003c00f3c
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccfce30cc30e00f403203c8cce
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 859479447
noncomputable def c1756tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de0001224000259699d5e5e0000a066bc80acb50000e04b2d400000002281000eca6ad00003ea1ab409af3a86ad000038002794000000004026bc80007949af20001e926bcb29ab40
noncomputable def c1756tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12ca1e00270d434b8000535038200000114e08000435038200009650e09735c3569e504d74d5a79573595969e500014d5a67413595969e504d70d5a795735d3569e5
noncomputable def c1756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70609309) c1756tll c1756tlr
noncomputable def c1756trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d6ca6a139735b29a84e5cd7a86a1380006a1a84e04d7a86a138000329a84e9af200158f97358005cb204d600272c80099594d2e00274d434ba6b9d350d2e9ae656534b8003800963e
noncomputable def c1756trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9b29a5db9ae6ca6976c009ea1a5db9ae602b176c009812c5db9ae7a86976d735d350cea04d656533a9735c350cea5cd602b2998135c350cea04d74d433a97359594cea
noncomputable def c1756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83081480806) c1756trl c1756trr
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661205478702) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xca6b50d1594a6a10d4009600ac001200140010000), (unpackWindows 7 3 5 0x135e66b980135cd609ac0038000), c1756t⟩
theorem c1756tll_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tll.values = true := by
  decide +kernel
theorem c1756tlr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tlr.values = true := by
  decide +kernel
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70609309) c1756tll c1756tlr (by decide +kernel) c1756tll_closed c1756tlr_closed
theorem c1756trl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trl.values = true := by
  decide +kernel
theorem c1756trr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trr.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83081480806) c1756trl c1756trr (by decide +kernel) c1756trl_closed c1756trr_closed
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661205478702) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 91519447
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc7f3130c4f3c00c7c3130f0fc000f0f000000c00330033c
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380c3333830e03383ce0cc833d00cbff1f3c4ff100f40f2
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 155519447
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c7c31fcc4c3c0000c003c00f3c
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccce3f380f200f433d00c830e
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 219519447
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c7c31fcc4c3c0000c003c00f3c
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccce3f3800e00f403203c830e
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 411519447
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f313cf0031f0c4f000000c000c00c3c
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccce3f380f2ffc403d00c830e
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 475519447
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc4c3c0000c003c00f3c
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccce3f380f2ffc403d00c830e
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 539519447
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4f3c00c7c313300fc00000c003c00c3c
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c30e3338fce00c8332ffc403d0cf40f2
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 603519447
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c7c31fcc4c3c0000c003c00f3c
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f380030c0c30e00f403203c8cce
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 731519447
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c4c3c0000c003c00f3c
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccce3f380f2ffc403d00c830e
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
noncomputable def c1765M : Machine 4 := unpackMachine4 859519447
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7c31fcc7cf130f0f3c0000c003c00031
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c38cce3f38c0e00c80f2003830e
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 1051519447
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313cf0031f0c43c00000c003c00c3c
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c38cce3f38032f3c7ff100f40f2
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 1243519447
noncomputable def c1767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c7c31fcc4c3c0000c003c00f3c
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfce03cc30e00f403203c8cce
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1767t⟩
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tl.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 1310567447
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3338fceffc7f31f3c40f2f0c4f3c00c43c000000c030f0331
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 2590575447
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338030f3c03400f200fc800313c0c4303c00003c0000c3f000f1
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 2590583447
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1f037031f0c40f133f3cfc0000c3cf0f0031
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fcce0c3cf0f3fcbff233cbcf20fc8cce
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 2590591447
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x32c037c0dc3c7c3103c400d00c4cfcf3f0c3c0000c00f0f3031
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cccef33b30f3fc83f2cfc8cf203cb0f2f3cbff2
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 2590615447
noncomputable def c1772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0c3fc0d03c83f200c7c310000c3c33f00f1
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1772t⟩
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  decide +kernel
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 2590623447
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0c3c0f23037c0d0fcbc3103c4cfc0000c3c00c400d
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 2590631447
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3cc0e03c83f2333bc3103c4cfc0000c3c00c7c0d
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 2590639447
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0340f2f0c40f1c3c7cfc00c7c3c0000c3c33f3031
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30fffc8ccef3c83f23fcbcce
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 2590655447
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3103c70f133f3cfc0003c0030f0031
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff33830f3c3fff203c83f23fc8cce
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 2590663447
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f1c3c7cfc0000c3c33f0031
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ccce0fc8ff2ffcbcce
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 2590671447
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3103c70f133f3cfc0003c0030f0031
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fcce0c3cf0f3fcbff2f0c80f20fc8cce
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 2590695447
noncomputable def c1779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0c3fc3d03c83f200c7c310000c3c33f00f1
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  decide +kernel
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 2590703447
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4ffc0000c3c33f0031
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f2333bffdf3f43fd3ff40f2
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 2590711447
noncomputable def c1781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0c3fc3d03c83f200c7c310000c3c33f00f1
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1781t⟩
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  decide +kernel
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 3870567447
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f03c8cce00c400030f3c31
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 5534567447
noncomputable def c1783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f030c3c3333bff103c8fcefcc4031f0c4c3c00003003cf3cf1
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1783t⟩
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  decide +kernel
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 5598567447
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f030c3c3333bff103c8fcefcc7c310cc4f3c0000c3c00c7cf1
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 5854567447
noncomputable def c1785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce03cfc310000c3c00c40f2
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1785t⟩
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  decide +kernel
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 6174567447
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0f30fcccceffc40f23f3bf31f0c43313cf00000f00c3c00c7cf1
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 7710567447
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3830fffc40f2333bc31fcc4f3c0000c3c00c7cf1
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 8990567447
noncomputable def c1788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3830fffc40f2333bc31fcc4f3c0000c3c00c7cf1
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  decide +kernel
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 10270575447
noncomputable def c1789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3c00c4f000000c000c00c3c
noncomputable def c1789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce3f38032f3c7ff100340f2
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tl.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tr.values = true := by
  decide +kernel
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 10270583447
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031f0c4c3c0000c003c00f3c
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce3f38032f3c7ff100340f2
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 10270591447
noncomputable def c1791t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ce00c3c033200c340c32003c800313c0c430c00000033000c0f00c0d
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1791t⟩
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  decide +kernel
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 10270615447
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccce3f38032ffc400d03cbf3100c7c3130f00003000f003cf3cf1
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 10270623447
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccce3f38032ffc400d03cbf3100c7c3130f00003000f003cf3cf1
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 10270631447
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccce3f38032ffc400d03cbf3100c7c3130f00003000f003cf3cf1
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 10270655447
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccce3f38032ffc403d03cbf3100c7c3130f00003000f003cf3cf1
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 10270671447
noncomputable def c1796tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbed0098920db4016248bed0058920db4026248ce1000449001c5496380000000803384000b140070022c5001c949638
noncomputable def c1796tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xce5c1aa9c0d9d8c2868be7630a1a3395c6aa70be769ca1a0d9d2c2868007c1aa942fb401626036769ca1a2f9d2c2868
noncomputable def c1796tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 499558992) c1796tlll c1796tllr
noncomputable def c1796tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbf349ebe54001258d1d0006aa3474dcd27af958510001404000008501ce52527b03394561ec084b000140472c000909
noncomputable def c1796tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xd262ced73bf0a339d00d162ced73bc58b3b500d728ce773bdca339dbf361ebe54dcdaaaf95bf36aabe540370a339d
noncomputable def c1796tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 59282796437) c1796tlrl c1796tlrr
noncomputable def c1796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 221531905728) c1796tll c1796tlr
noncomputable def c1796trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xcef252b5e803454ad5a00d252b56b3bc54ad7ace100548b801c02522e0000851c080012387020006941c0b384015846
noncomputable def c1796trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbf36309688dcd2c25a2bf34b09688dcd8c25a2bf30098628dcda725a2373005862afcc01618a373009862afcda725a2
noncomputable def c1796trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 222203096442) c1796trll c1796trlr
noncomputable def c1796trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x252387f3bd2c1ace00d6306b3b3bd8c1ace00d69c6b3b3bda71acecef71a9ea803706a7aacefc1a9ea80352c1ace
noncomputable def c1796trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2fcf069cbf37371a72fefcdc69cbf373c1a72fcdcc563087000c1a50dcdcc54b087bf3152c21efcc563087
noncomputable def c1796trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 29791287) c1796trrl c1796trrr
noncomputable def c1796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 902211498) c1796trl c1796trr
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 222207456181) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x6304b069cc1a71a158252152009005002000), (unpackWindows 7 2 6 0xbf3373cefce100d007000), c1796t⟩
theorem c1796tlll_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tlll.values = true := by
  decide +kernel
theorem c1796tllr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tllr.values = true := by
  decide +kernel
theorem c1796tll_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 499558992) c1796tlll c1796tllr (by decide +kernel) c1796tlll_closed c1796tllr_closed
theorem c1796tlrl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tlrl.values = true := by
  decide +kernel
theorem c1796tlrr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tlrr.values = true := by
  decide +kernel
theorem c1796tlr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 59282796437) c1796tlrl c1796tlrr (by decide +kernel) c1796tlrl_closed c1796tlrr_closed
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 221531905728) c1796tll c1796tlr (by decide +kernel) c1796tll_closed c1796tlr_closed
theorem c1796trll_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796trll.values = true := by
  decide +kernel
theorem c1796trlr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796trlr.values = true := by
  decide +kernel
theorem c1796trl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 222203096442) c1796trll c1796trlr (by decide +kernel) c1796trll_closed c1796trlr_closed
theorem c1796trrl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796trrl.values = true := by
  decide +kernel
theorem c1796trrr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796trrr.values = true := by
  decide +kernel
theorem c1796trr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 29791287) c1796trrl c1796trrr (by decide +kernel) c1796trrl_closed c1796trrr_closed
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 902211498) c1796trl c1796trr (by decide +kernel) c1796trl_closed c1796trr_closed
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 222207456181) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 10270695447
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313cf0031f0c40c00000c003c00c3c
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce3f38032f3c7ff100f40f2
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 10270703447
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc7ff103c7c31fcc7cf13ff0f3c33f0f000000c0030f0031
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0c3c3f200c80f233383fd3ff4cfdf0f7f3df3f7ffd
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 10270711447
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccce3f38032ffc403d03cbf3100c7c3130f00003000f003cf3cf1
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 11614567447
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f333bff103c8fcefcc4031f0c4c3c00003003cf3cf1
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 11678567447
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f333bff103c8fcefcc7c310cc4f3c0000c3c00c7cf1
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 11934567447
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3ccceffc40f23f3bc31fcc4f3c0000c3c00c7cf1
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 11998567447
noncomputable def c1803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3ccceffc40f23f3bc31fcc4f3c0000c3c00c7cf1
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1803t⟩
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  decide +kernel
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 12574567447
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f3803303cbcf1ffc4cce0cc4031f0c4c3c00000c03cf3f31
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 12702567447
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330c3ccceffc40f23f3bc31fcc4f3c0000c3c00c7cf1
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 14110575447
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3130f0f3c00c43c000000c03300fc0
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce3f3830dfcc7cf1ffc40f2
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 14110583447
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f1f037c3100c703103c7c3c33f3cc00000cc030f3cfc
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffcceffc8cce0cffcf20fc80f23c37f0d33c8ff2
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 14110591447
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c340f233380310000cc030f3c31
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 14110615447
noncomputable def c1809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3338fce0c37cf1ffc40f2f0c4f3c00c4fc00000cc030f3f31
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1809t⟩
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  decide +kernel
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 14110623447
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3338fce0c37cf1ffc40f2f0c4f3c00c4fc00000cc030f3f31
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 14110631447
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3130f0f3c00c4cc00000c003c00fc0
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03c8cce3f3830df3c7ff10034032
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 14110655447
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0cf40f233380310000cc030f3c31
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 14110671447
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00c7c310cf4c3c0000cc0f303c3c
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce03c8cf2f3cbcce
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 14110695447
noncomputable def c1814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3c00c4fc000000c03300c3c
noncomputable def c1814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce3f3833dfcc7cf1ffc40f2
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1814t⟩
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tl.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tr.values = true := by
  decide +kernel
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 14110703447
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc7f3100c7c3103c4f3c33f0fc00000cc030f0ffc
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0cfc3f2fff40f2333bcfd0ff7f3df0f433d33f4ffd
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 14110711447
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3338fce0cf7cf1ffc40f2f0c4f3c00c4fc00000cc030f3f31
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 15454567447
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc4c3c00000c00f00f3c
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f38fce0c0c0f2f3c4ff1ffc4cce
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 15774567447
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcfce0c0ccceffc40f20f3bcf1fcc4cf100c400030f0f3cf0c4ff1
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 15838567447
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcfce0c0ccceffc40f20f3bcf1fcc4cf100c400030f0f3cf0c4ff1
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 16414567447
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c4331fcc4f3c00000c030f0031
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfce0ccccce3fc7ff103c83ce
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 16542567447
noncomputable def c1821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcfce0ccccceffc40f20f3bcf1fcc4cf100c400030f0f3cf0c4ff1
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1821t⟩
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  decide +kernel
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 16606567447
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1fcc4cf1f3c40310000c3c3cf3c31
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f30fccfce03c8cce0f38333
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 16670567447
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffccef3c8cce0cffc3103cbc3c0000c3c00c4cf2
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 18334567447
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3133c4f3c0000c3c0cf0031
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0ccc33f0c3ceffc40f23338fce
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 18654567447
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffcf3f338cf30cffc3103cbc3c0000c3c00c4cce
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 19102567447
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccf33fccfce33383ce0ccfff1fcc7cf100c400030f0f3cf0c40f2
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 20510567447
noncomputable def c1827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3833f03cbcf1ffc4cce0cc4031f0c4c3c00000c03cf3f31
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1827t⟩
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  decide +kernel
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 21790575447
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0310c3f03cfc000c7ccc000003c000f0300303c
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc30ce0f33800f2033c4f00d3cc3403f2
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 21790583447
noncomputable def c1829tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a04ef980097dc7cde0000a066f80000281000e9655e50ea980057dc000000004026f98000794000e0009e526a980057dc
noncomputable def c1829tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a9959553d3bf00026ec4003959553d3aa656554f4eac0005bb101de000122553780008157cde00020966ac0005bb1
noncomputable def c1829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39408257) c1829tll c1829tlr
noncomputable def c1829trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe00258f800032a53823be600158fa6f9800563e7cd402b3154077812cc559be656554f407500acc5554d402b31540000045382
noncomputable def c1829trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f3780acacf000004b2a7c07780acacf54de02b2b3df3500b79e27cde001670807500b79e254d402de78807781379e2
noncomputable def c1829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1458007202242) c1829trl c1829trr
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029069952317) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x965409600ac001200140010000), (unpackWindows 12 3 5 0x9be677ce6a99d537cdea9bc077be6a54d403a80038000), c1829t⟩
theorem c1829tll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tll.values = true := by
  decide +kernel
theorem c1829tlr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlr.values = true := by
  decide +kernel
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39408257) c1829tll c1829tlr (by decide +kernel) c1829tll_closed c1829tlr_closed
theorem c1829trl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trl.values = true := by
  decide +kernel
theorem c1829trr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trr.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1458007202242) c1829trl c1829trr (by decide +kernel) c1829trl_closed c1829trr_closed
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029069952317) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 21790591447
noncomputable def c1830tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d26f545af1b4980006a46d265545af1b49a5516bc000e5545a50003a55169400000000401b498000694000e0009a50003bd51694
noncomputable def c1830tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa4db17aa914076812aa45a4da04aa914076c5eaa4501da000122407680aaa4500000008a0400025512810000f544a0693680aaa45
noncomputable def c1830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2832128279169) c1830tll c1830tlr
noncomputable def c1830trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b68a8be6aa6da00059aa3b6800266aa6da00099aa00000114e080002a25382a4da5545f44076bd517d1a4daf545f44eda00059aa
noncomputable def c1830trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b6917aa33ceda00aa8cf9b6802aa33ceda45ea8cf6d26a8bd4d8000012a89f6d2600154d80038009536000ea8bd4d800045ea89f
noncomputable def c1830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669903280554) c1830trl c1830trr
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31831955409) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf5452a89551545f17a809500aa001200140010000), (unpackWindows 7 3 5 0x136d0eda3693a4da03b40038000), c1830t⟩
theorem c1830tll_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tll.values = true := by
  decide +kernel
theorem c1830tlr_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tlr.values = true := by
  decide +kernel
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2832128279169) c1830tll c1830tlr (by decide +kernel) c1830tll_closed c1830tlr_closed
theorem c1830trl_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830trl.values = true := by
  decide +kernel
theorem c1830trr_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830trr.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669903280554) c1830trl c1830trr (by decide +kernel) c1830trl_closed c1830trr_closed
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31831955409) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 21790615447
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f133f0ffc0000c3c3cf0031
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fc8cce3f3bfcdf037f0df3340f2
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 21790623447
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f133f0ffc0000c3c3cf0031
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0cfc0f20fc8ccefc37ccd3037c0d3c37fcd
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 21790631447
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f133f0ffc0000c3c3cf0031
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf0e3338fce03c83f2fc37ccdff34c0e
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 21790655447
noncomputable def c1834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cc00003c00fc03fc0
noncomputable def c1834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c4031f3f0ffcfff3c31
noncomputable def c1834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1834tll c1834tlr
noncomputable def c1834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff4cfdf3f7f3d30f7c3d3cf40fd
noncomputable def c1834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcfce0fc8ccef33bfce
noncomputable def c1834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1834trl c1834trr
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1834t⟩
theorem c1834tll_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tll.values = true := by
  decide +kernel
theorem c1834tlr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tlr.values = true := by
  decide +kernel
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1834tll c1834tlr (by decide +kernel) c1834tll_closed c1834tlr_closed
theorem c1834trl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834trl.values = true := by
  decide +kernel
theorem c1834trr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834trr.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1834trl c1834trr (by decide +kernel) c1834trl_closed c1834trr_closed
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 21790663447
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3dffc40f1f3c4c3df0c4ffc00c4f3c0000c3c33f3f31
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfffcef338fce0cfc0f20fcbcfd03f4cfdfff4cce
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 21790671447
noncomputable def c1836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c3cf3f3cf303fc00003c00fc00c3c
noncomputable def c1836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf7ff130f7c3dfcc40f1fff0031f0c7cf1
noncomputable def c1836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1836tll c1836tlr
noncomputable def c1836trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bcf20fcbff2f0cbf3233f7cfdfff40f2
noncomputable def c1836trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f3f3bfcefc38ccef33803f
noncomputable def c1836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1836trl c1836trr
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836tll_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tll.values = true := by
  decide +kernel
theorem c1836tlr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tlr.values = true := by
  decide +kernel
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1836tll c1836tlr (by decide +kernel) c1836tll_closed c1836tlr_closed
theorem c1836trl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836trl.values = true := by
  decide +kernel
theorem c1836trr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836trr.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1836trl c1836trr (by decide +kernel) c1836trl_closed c1836trr_closed
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 21790695447
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f133f0ffc0000c3c3cf0031
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fc8cce3f3bffdf0f7f3df3f40f2
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 21790703447
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7ff1fcc40f1f3c4ffc00c4f3c0000c3c33f3c31
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0cfc0f20fc8cce0ff4ffdfcf4cfdf3f7ffd
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 21790711447
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f133f0ffc0000c3c3cf0031
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fc8cce3f3bffdf0f7f3df3f40f2
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 23070567447
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3833fffc40f2333bc31fcc4f3c0000c3c00c7cf1
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 24414567447
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f3100c4c31f0c4c3c0cf03c000000c000f0f3c
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c33f0f38fce0c0c0f20338ff133c7cf1ffc4cce
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1841t⟩
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tl.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tr.values = true := by
  decide +kernel
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 24734567447
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c33f333bff103c8fcefcc4031f0c4c3c00003003cf3cf1
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
