import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1799M : Machine 4 := unpackMachine4 2207843257
noncomputable def c1799tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x6d58d60118194521b563591460651486d58d64606514521b563599451451486d58d68194514521b563599819451486d58d60114514521b563580000451486d58d60004514521b563580000011100000000000000c0096d530000000a0c0002560000034441b56359145145148
noncomputable def c1799tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x25b799451819700096de81946065c0025b7804518197025b54c6606602990025b780011819700096de45146065c096d531945180a6425b54c819460299096d530045180a646d58d6819819452096d530001180a6425b54c451460299096d531181980a64
noncomputable def c1799tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1969820819442258248) c1799tlll c1799tllr
noncomputable def c1799tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x25b563651451816496d58e06514605925b563011451816400002400034605925b563000451816496d58d145146059000000000003100400095a0660651806d530a000000100400095914606518000001e66066065c0000958046065180000256651819460096d58c000046059
noncomputable def c1799tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1b54c299451452816d530a8194514a05b54c280451452816d530a0000114a05b54c280011452816d530a4514514a0400096d14606607900025b65181981e496d58d98194605925b563460651816400002598194605900025b01181981e4000002066066079
noncomputable def c1799tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2549089591385) c1799tlrl c1799tlrr
noncomputable def c1799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8321525881200) c1799tll c1799tlr
noncomputable def c1799trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x25b54c4514523ca896d531945148f2a25b54c0004523ca8000002065181c2625b54c0000043ca896d530045148f2a0000006606601c09b54c2a0660652810000000000c41c09b54c291460652816d530a6606514a05b54c280460652816d530a6518194a0400000000d181c26
noncomputable def c1799trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x19460709030000090000c4587c00000206601c9030096d5819460723800000000c41c9030000000d181c240c025b54045181c8e0096d54514607238000025181981c6e25b54c4606523ca896d531981948f2a0096d50004607238025b55945181c8e
noncomputable def c1799trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 679290517402717994) c1799trll c1799trlr
noncomputable def c1799trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x25b56381945258fc96d58d18194963f25b56345145258fc96d58c00114963f25b56301145258fc96d58d94514963f0096d581948f8ccc025b5514523e3330096d565148f8ccc025b5400043e333000009660660587c000002066071e270096d501148f8ccc96d58c00001163f
noncomputable def c1799trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x96d18194558300025b660651560c000026065181b7300025b65181c795c00002400d181b7300025b0000d1560c025b56066064c4700025b01181c795c025b55146064c470096d5000003311c025b54046064c470096d5651819311c00096d146071e57
noncomputable def c1799trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 679296810007959103) c1799trrl c1799trrr
noncomputable def c1799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2549089834527) c1799trl c1799trr
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1969412867267777153) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 32 4 6 0x6606604606608194606514604514600114600034600004608198196518194518190118196606524606528194526514524514520114520004526606514606518194516514514514510114510004510000d10000110000c4000004000003000000), (unpackWindows 6 4 6 0x25b56300025b0096d525b54c000009000000), c1799t⟩
theorem c1799tlll_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799tlll.values = true := by
  decide +kernel
theorem c1799tllr_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799tllr.values = true := by
  decide +kernel
theorem c1799tll_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1969820819442258248) c1799tlll c1799tllr (by decide +kernel) c1799tlll_closed c1799tllr_closed
theorem c1799tlrl_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799tlrl.values = true := by
  decide +kernel
theorem c1799tlrr_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799tlrr.values = true := by
  decide +kernel
theorem c1799tlr_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2549089591385) c1799tlrl c1799tlrr (by decide +kernel) c1799tlrl_closed c1799tlrr_closed
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8321525881200) c1799tll c1799tlr (by decide +kernel) c1799tll_closed c1799tlr_closed
theorem c1799trll_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799trll.values = true := by
  decide +kernel
theorem c1799trlr_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799trlr.values = true := by
  decide +kernel
theorem c1799trl_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 679290517402717994) c1799trll c1799trlr (by decide +kernel) c1799trll_closed c1799trlr_closed
theorem c1799trrl_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799trrl.values = true := by
  decide +kernel
theorem c1799trrr_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799trrr.values = true := by
  decide +kernel
theorem c1799trr_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 679296810007959103) c1799trrl c1799trrr (by decide +kernel) c1799trrl_closed c1799trrr_closed
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2549089834527) c1799trl c1799trr (by decide +kernel) c1799trl_closed c1799trr_closed
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 3) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1969412867267777153) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 2207843457
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x129480004839a52000120c0000064382000038eb09af36000472e9b160000804000000320100000000602f36000058c0268000e2400048071d51
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x48e3abe3026e01c67afb79808eeb3bcfa0012eed37980036479f6e000264c0048064a1fede6000120c0000c8748300011d6120d379808eeb3
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3243908269187) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x71d007100c800100018000), (unpackWindows 11 3 5 0x179f67db8137ede69bcef365e699a5294a40048000), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3243908269187) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 2214259217
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc13304ff00004301c3c0cf000c3030ccc33f0
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c3320cf80f303343cd3f0400d0c34032
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 2214291217
noncomputable def c1802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0cfc333000c30300cc30f0
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303c3323304fc10f3433e
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1802t⟩
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tl.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 2214299217
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cfc0ff00c070f000c3030ccc0cf0
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303c3323f043cd00c833e
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 2214307217
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0f3303c3323f043cd0cf80c1cfc0ff0c3c0030c0c333033c0cc1
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 2214339217
noncomputable def c1805tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30f033c333000c3030f0c3f30
noncomputable def c1805tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f04cc1f307f013fc3ff0f0040c1
noncomputable def c1805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c1805tll c1805tlr
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0f3303cf3ef0f833efcf83323ff7ffdf3f7c3dfcf4cfd0ff4c3e
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1805t⟩
theorem c1805tll_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tll.values = true := by
  decide +kernel
theorem c1805tlr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tlr.values = true := by
  decide +kernel
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c1805tll c1805tlr (by decide +kernel) c1805tll_closed c1805tlr_closed
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 2214371217
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10fc33f03fc30f000c3030ccc0cf0
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303c3320f04fc10ff433e
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 2214379217
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073f03fc30f000c3030ccc0cf0
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303c3320f04fc10ff433e
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 2217443217
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c33e3f0433203cf3f0030733000c3030c3c0cc1
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 2220643337
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cfc00cc0f3333000c30300cc30f0
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03ccc0f3c3cff23f0433233c833e
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 2220643537
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33040fc0ff00c1c3c03f000c3030ccc33f0
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03ccc0f3c3cff23f0433233c833e
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 2223843257
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03200cc8f0c1fc30433c1f00330001000c3c030303c000c1
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33c33f3fc03c330f3c3cff0f33ccfbf33e03cf80cf3
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x3f3c3f00), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 2223843457
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03e0cf0733c100ccb3001000c0c0f0f00f000c1
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cf0cfcf33f30cc3ff033f3cfb30333c0cc0cf3
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 2230243217
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03ccc0f0cc83c13f0433e03070f0cfc333000c303003c0cc1
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 2233443217
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c33e3f0433203cf3f0030733000c3030c3c0cc1
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 2239843217
noncomputable def c1815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c33e3f0433203cf3f0030733000c3030c3c0cc1
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1815t⟩
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  decide +kernel
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 3459051217
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cc040c1c3043f000c033003c3001
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03ccc0f3c3c332003430d30c8f32
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 3459067217
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320ccb33230cb30d00cbc32c0370c1003730100c3001030430d
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccffc3fc0f3c3c0cfcfcfcf30fcf0f303c80f333ccc0f
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 3459091217
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3c0cf03cc3323cc8c0f0c370c1003730100c30010304c32
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 3459099217
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0f3c3cf3230c833203cc30dc30400dcc0403000070010304032
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 3459131237
noncomputable def c1820t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c0ccf0ccc803fd00cc80cf33030430cc0030430f0000c3003030030033d
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1820t⟩
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820t.values = true := by
  decide +kernel
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 3459131337
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc040c13c30cccc00400c3030f3000c0c3033c030c
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f033cf3203ccc0f0ff4c3200f433d03f4332
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 3459131537
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0073010ff00fc33f0ffc30f03f03fc0f3000c0c3033c0f3c
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3c0cf03cc3323cc8c0f0ff433d03f73c1c3043c100f4c32
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 3478339217
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03070c1330730100c30013004f01
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03ccc0f3c3c00e30c83323cc830e
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 3510339217
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc1300730100c00f0c004f01
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f033c33e03ccc0f0cc8f3200f433d30c803e
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 3494347217
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f400fd0c3f4f0fd00304c0c1000c0f030fc0c0033d
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf033cc330f0333cf03e0ccc830f20c0fbf03e
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 3459171217
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0730100c00f0c0040c1
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3cf320cf4c320cc80f3
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 3459179217
noncomputable def c1827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3c0cf03cc3323cc8c0f0cf70c100f730100c30010304c32
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1827t⟩
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  decide +kernel
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 4742243337
noncomputable def c1828tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3303cccfc000c0c300f0c3c033000c3030ccc03f0
noncomputable def c1828tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32c0c8332cccb3c13f07cc1c304cc10f07fc1
noncomputable def c1828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1828tll c1828tlr
noncomputable def c1828trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf3c33b3ce03cf30e3c3b00ecfc800e0c3bf0e
noncomputable def c1828trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c0cfc33cccff03cf0f3fcfff3303ff0f
noncomputable def c1828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1828trl c1828trr
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1828t⟩
theorem c1828tll_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tll.values = true := by
  decide +kernel
theorem c1828tlr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tlr.values = true := by
  decide +kernel
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1828tll c1828tlr (by decide +kernel) c1828tll_closed c1828tlr_closed
theorem c1828trl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828trl.values = true := by
  decide +kernel
theorem c1828trr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828trr.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1828trl c1828trr (by decide +kernel) c1828trl_closed c1828trr_closed
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 4742243537
noncomputable def c1829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc030403c0cf00fcc3c03f000c033003c33f0
noncomputable def c1829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfcb3323ccbf32ff070320f073c13f04332
noncomputable def c1829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1829tll c1829tlr
noncomputable def c1829trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf3ce03cf0f33c3bf0ec03830ecc3b0ce
noncomputable def c1829trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3f0cf333fccf3c3ff0fffccc0ff03c0cf
noncomputable def c1829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1829trl c1829trr
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1829t⟩
theorem c1829tll_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tll.values = true := by
  decide +kernel
theorem c1829tlr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tlr.values = true := by
  decide +kernel
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1829tll c1829tlr (by decide +kernel) c1829tll_closed c1829tlr_closed
theorem c1829trl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829trl.values = true := by
  decide +kernel
theorem c1829trr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829trr.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1829trl c1829trr (by decide +kernel) c1829trl_closed c1829trr_closed
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 4745443217
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30e003b00efccb3323ccb0f2c0cb0c100c830100c00010304332
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cf0ffc3f0cf303cff3ffcccf303cf0f3f3cfc0f
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 4758259217
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cbc0320c334f0cdfc33400c130037f030000c0f030c0007c00d
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f3c33c33f33c03ff00f3c3cff0f3303cbc00e0c3cc0cf3
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 4758267217
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c800ec0c8332ccc80cd3337c3000c0c300307ccd
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3fccf303fc0f3c3fcf33fcc0f30c3b30e33cfff3
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 4758275217
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f3303cbc00ef00cb0032300c803323c33430cdcc337f030000c0f03000307f0cd
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3cf0cf3c03fc00fcc03ff00fccfcc0cf30cfccf0f30c3cf30f3fc3ccc00f
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 4758299217
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8ccdf337f0d0c34f0d0334c0d030400d000403030c3c300c07c0d
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf3c3ff0f303cff3ffcfc0f33cf30e03cf0f20ccb332c03bcf3
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 4758307217
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3cf0cf033cfcc0e00c3833f3303c830cd00cc80c30000c0f03000307c00e
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 4758315217
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03b30e03c8332cccb0f2f3340cd3337c3000c0c300307032
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cf0ff03c30ffc3cff3ffcfcf303cccf30fccc0f
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 4758355217
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3cbcfdc0c833203040fd00c0c30f0c0cfd
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0ff33cc0ff03cf0ff3ccff3cc380f333cfff3
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 4758379217
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccb0320cc8ffdf3f43fdfff40fd03043c13cc003030c3c30fcc0cfd
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0fffccc0f3c3fcf303cccf3c33b3f2c03b30ecf38ff3
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 4758387217
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcbc00e303c83cfd00cc8ccf2033040f3000304fc30000c0f0303ccc030fd
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccf3cf3c3f0f0ffcc330f3c33c03ce033cfc0cef0c3bcf0ef333833f3
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248846) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248846) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 4758395217
noncomputable def c1840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3b0f2c038332f3f7032ccc80fdfcc00c10cc003030c3c303cc0cfd
noncomputable def c1840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf3c3ff0ff33cc0f3fcfff3f3cf0ce03cccf30fcfc0f
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1840t⟩
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tl.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tr.values = true := by
  decide +kernel
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 4761491217
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3cf0cf0c0380cf30cfcc0332303c800c1000c0f00100037c00e
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 4761571217
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f230fc8003d00cc80f323cc0400c1000c000f03c00403c1
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cf3cf3c3ff30cc3c3f0ff03380cf30c03bcc0e0f03833f3
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 4774259217
noncomputable def c1843tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0c040c1c304cf000c0c303cc0001
noncomputable def c1843tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c0c8332cccb3cd03370cd0f34032
noncomputable def c1843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1843tll c1843tlr
noncomputable def c1843trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cc33ec3c803ec0fb33e
noncomputable def c1843trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cf0fffccc0ff03ff0f
noncomputable def c1843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1843trl c1843trr
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1843t⟩
theorem c1843tll_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tll.values = true := by
  decide +kernel
theorem c1843tlr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tlr.values = true := by
  decide +kernel
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1843tll c1843tlr (by decide +kernel) c1843tll_closed c1843tlr_closed
theorem c1843trl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843trl.values = true := by
  decide +kernel
theorem c1843trr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843trr.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1843trl c1843trr (by decide +kernel) c1843trl_closed c1843trr_closed
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 4774267217
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003ef03c8003ef0cc80332c0cc8c0f2c033700c1003373030000c0303000307c0cd
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cfccc3ff3f30cc3ff30fccfcffcf30cfcfccf3033cf0cf33f3ccf3f3
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 4774275217
noncomputable def c1845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cd33c00c100c0c303cc30c1
noncomputable def c1845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e03cb0f200f8f32c0c8332cccbf32
noncomputable def c1845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1845tll c1845tlr
noncomputable def c1845trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3ccf80f3c3cfcf3
noncomputable def c1845trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cf0f303fc0f0c3ff0f
noncomputable def c1845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1845trl c1845trr
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1845t⟩
theorem c1845tll_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tll.values = true := by
  decide +kernel
theorem c1845tlr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tlr.values = true := by
  decide +kernel
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1845tll c1845tlr (by decide +kernel) c1845tll_closed c1845tlr_closed
theorem c1845trl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trl.values = true := by
  decide +kernel
theorem c1845trr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845trr.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1845trl c1845trr (by decide +kernel) c1845trl_closed c1845trr_closed
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 4774299217
noncomputable def c1846tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ffdc6366f0027718d9bc13fdc6366f04ff638d9bc3ffd80766f0027638d9bc3ffd8e366f0027601d9bc3f458e318d8fd1718c6363f4580038d800000000603f458000180fd1601c63613fd80766f0
noncomputable def c1846tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ffa4631b2dffe838c6cb53fa4631b2dffe801c6cb7ffa0003b2d4fe801c6cb53fa0e31b2d00018c6309400036d8c2500016c6309400063182010000db608040005b18201000166db0953fa0003b2d
noncomputable def c1846tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1846tlll c1846tllr
noncomputable def c1846tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13ffc6cdb6d00131b36db409fc6cdb6d4ffe3b36db40048ecdb6d027e3b36db7fff8ecdb6d4fff18db947fff8e36e51027f18db94409f8e36e514ffe01db947fff8076e514ffe38db947fffc636e51
noncomputable def c1846tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13ffe318c7d00138c631f409fe318c7d4fff6c631f4004db18c7d027f6c631f7fffdb18c7d4ffedb631f4004b6d8c7d027edb631f53ffd9b6c7d001366db1f409fd9b6c7dffff66db1f7fffb6d8c7d
noncomputable def c1846tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4397986536301) c1846tlrl c1846tlrr
noncomputable def c1846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42815942225) c1846tll c1846tlr
noncomputable def c1846trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ffa59b69e2ffe91b367693fa59b69e2ffe918d96dbffa00765b6ffe838d96dbffa0ecd9da02696c61e4809a00037920268db61e48000630438200000190e080005b043824fe8000163809a6318792
noncomputable def c1846trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6087483ffff1b737f80000c87483027f1b737fbfff8edcdfe00131b737f93ffc6dcdfe027e3b737fbffa63189e200123b737fbffa5b189e2ffe8db627893fa5b189e24fe98c627893ff8edcdfe
noncomputable def c1846trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1372836432354) c1846trll c1846trlr
noncomputable def c1846trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13ffe318a4f4fff6c6293ffffdb18a4f4ffedb6293d3ffd9b6a4fffff66da93ffffb6d8a4ffffe3b3693c09fdb18a3f027f8c628fc09f8003a3f00136c1287c004e304a1f027edb628fffffc6cda4f
noncomputable def c1846trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4fff8c4ff4ffffe313fd3ffff6c4ff4c09fdb13fd34fff6c4ff4c09fe313fd34ffedb4ff4ffffd9b3fd3027edb4ff4c004e30ffd3001201bff4c004db0ffd34fff66cff4ffffb6d3fd3
noncomputable def c1846trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4398016203343) c1846trrl c1846trrr
noncomputable def c1846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208371743) c1846trl c1846trr
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4398016203901) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x6318b630db6231b0e36b36c01da3188e3100e31b34766e304b60801900018000), (unpackWindows 7 3 5 0x1fffd3ff813fffe89fd00048000), c1846t⟩
theorem c1846tlll_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tlll.values = true := by
  decide +kernel
theorem c1846tllr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tllr.values = true := by
  decide +kernel
theorem c1846tll_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1846tlll c1846tllr (by decide +kernel) c1846tlll_closed c1846tllr_closed
theorem c1846tlrl_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tlrl.values = true := by
  decide +kernel
theorem c1846tlrr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tlrr.values = true := by
  decide +kernel
theorem c1846tlr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4397986536301) c1846tlrl c1846tlrr (by decide +kernel) c1846tlrl_closed c1846tlrr_closed
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42815942225) c1846tll c1846tlr (by decide +kernel) c1846tll_closed c1846tlr_closed
theorem c1846trll_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846trll.values = true := by
  decide +kernel
theorem c1846trlr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846trlr.values = true := by
  decide +kernel
theorem c1846trl_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1372836432354) c1846trll c1846trlr (by decide +kernel) c1846trll_closed c1846trlr_closed
theorem c1846trrl_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846trrl.values = true := by
  decide +kernel
theorem c1846trrr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846trrr.values = true := by
  decide +kernel
theorem c1846trr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4398016203343) c1846trrl c1846trrr (by decide +kernel) c1846trrl_closed c1846trrr_closed
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208371743) c1846trl c1846trr (by decide +kernel) c1846trl_closed c1846trr_closed
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4398016203901) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 4774315217
noncomputable def c1847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f80332303cbc0cd000c3303000307c032
noncomputable def c1847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33ff00f0cc3c0cf3fccccf0f3fc3cc33f3
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1847t⟩
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  decide +kernel
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 4774339217
noncomputable def c1848tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc130f40c1f007f01c307f3033c3c3000c0c303cc3cf0
noncomputable def c1848tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8332cff4ffdfff4cfdf3f40fd3cf7f3dc3f43fd
noncomputable def c1848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1848tll c1848tlr
noncomputable def c1848trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80f30cfb33e3cfb03e30fb0f23ccbf3200fbc3e
noncomputable def c1848trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffc3c0cfc33cc0ff03cff333cfcf3ffccf0f
noncomputable def c1848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1848trl c1848trr
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1848t⟩
theorem c1848tll_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tll.values = true := by
  decide +kernel
theorem c1848tlr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tlr.values = true := by
  decide +kernel
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1848tll c1848tlr (by decide +kernel) c1848tll_closed c1848tlr_closed
theorem c1848trl_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848trl.values = true := by
  decide +kernel
theorem c1848trr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848trr.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1848trl c1848trr (by decide +kernel) c1848trl_closed c1848trr_closed
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 4774347217
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f430fdcc3f4f0fdfc0c000c1000c330303c0c3c0fd
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33c33f3ccfcc330f3c0fbf03e303cbc03ecc0f80cf3
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 4774355217
noncomputable def c1850tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f4cf000c0c303cc00c1
noncomputable def c1850tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfbf32c3cb332cff70320cc8f32
noncomputable def c1850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1850tll c1850tlr
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333ff0ff03cf0f033fff3f3ccff3c3cc33eccf80f333ccc0f
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1850t⟩
theorem c1850tll_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tll.values = true := by
  decide +kernel
theorem c1850tlr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tlr.values = true := by
  decide +kernel
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1850tll c1850tlr (by decide +kernel) c1850tll_closed c1850tlr_closed
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 4774395217
noncomputable def c1851t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cffcfcc33f33cfcc330ff00f80332303c800c1000c33030f03f40cf3
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1851t⟩
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  decide +kernel
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 4777443217
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e00fb03efccb3323ccb0f2c0cb0c13304f0100c0c010304332
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cf0ffc3f0cf303cff3ffcccf303cf0f3f3cfc0f
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 4790259217
noncomputable def c1853tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cdfcf3433cd30337c0cdccf3400c1c0307f0f0000c0f0f000007000d
noncomputable def c1853tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f3303cfc03e303cbc0f2003cf033230ccbc032c00c8c03200ccbc332
noncomputable def c1853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1853tll c1853tlr
noncomputable def c1853trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf30cfcf3cf3f33cc3cf33f3cc0cf3c33ccf0f30c3cf30f3fc3ccccf3
noncomputable def c1853trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cfccc3cf30ffcc3cf00ffc03c300f3cfcff3f3cc03c330f
noncomputable def c1853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1853trl c1853trr
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1853t⟩
theorem c1853tll_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tll.values = true := by
  decide +kernel
theorem c1853tlr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tlr.values = true := by
  decide +kernel
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1853tll c1853tlr (by decide +kernel) c1853tll_closed c1853tlr_closed
theorem c1853trl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trl.values = true := by
  decide +kernel
theorem c1853trr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trr.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1853trl c1853trr (by decide +kernel) c1853trl_closed c1853trr_closed
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 4790267217
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcb332c3cb0323f37fcd0cc83c1ffc00c10fc003033c3cf03fc03cd
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0fffccc0f3c3fcf303cccf30ffb33e03fb0fecff8ff3
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 4790275217
noncomputable def c1855tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30403c13cfc0cff03ffc0ccf03f3c0f0f0000c0c0f0033c0c3f0
noncomputable def c1855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fb033e30fc8cff2c00f80f32303c83fcd0ff0433cd00cc8ccf2
noncomputable def c1855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1855tll c1855tlr
noncomputable def c1855trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3ff80cf3c0ffbc3fec3ffbc0fec33fbcf3e03cfb0f3ec03fbccfe
noncomputable def c1855trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcf3ff3cfccf30f3cf3cf3033cf0cf0ffcc330f0fc3ccccf
noncomputable def c1855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1855trl c1855trr
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3300), c1855t⟩
theorem c1855tll_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tll.values = true := by
  decide +kernel
theorem c1855tlr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tlr.values = true := by
  decide +kernel
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1855tll c1855tlr (by decide +kernel) c1855tll_closed c1855tlr_closed
theorem c1855trl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trl.values = true := by
  decide +kernel
theorem c1855trr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trr.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1855trl c1855trr (by decide +kernel) c1855trl_closed c1855trr_closed
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
