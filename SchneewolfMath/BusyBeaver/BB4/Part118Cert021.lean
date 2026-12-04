import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1789M : Machine 4 := unpackMachine4 12585353217
noncomputable def c1789tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03400c100f04300d0f0043301000c000f00c0043f01
noncomputable def c1789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf32300c8cc3230cc833cd0fc3430cd0f3343fcd
noncomputable def c1789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1789tll c1789tlr
noncomputable def c1789trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3e33fc83ff2000f8c3f20c3c8ccf20f3c833f2
noncomputable def c1789trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0003c0c0f00c3c0033033f803fe03ff80c33
noncomputable def c1789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1789trl c1789trr
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1789t⟩
theorem c1789tll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tll.values = true := by
  decide +kernel
theorem c1789tlr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlr.values = true := by
  decide +kernel
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1789tll c1789tlr (by decide +kernel) c1789tll_closed c1789tlr_closed
theorem c1789trl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trl.values = true := by
  decide +kernel
theorem c1789trr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trr.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1789trl c1789trr (by decide +kernel) c1789trl_closed c1789trr_closed
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 14505353217
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd00f3433cd0c3343f01003043ccd0c00433f00ffc030f0000c00c300f3c03c01
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f03c0c033f00ff8003e030f80ffe33fc83cf230fc8cf32300c8cc320c3c83ff2
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 15145353217
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3400cd0c03400c100f04330d0f3c030f0033c03330000c030300fcc03001
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc033f03ccc03fe00ccc003f003f830f2000f803cd033343ccd300c80cfe
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 15337353217
noncomputable def c1792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3430cd0f3343001000c030f00f3c000c1
noncomputable def c1792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc03f303fcc0f330c3c8003e00ff80cf3
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1792t⟩
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tl.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tr.values = true := by
  decide +kernel
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 20521353217
noncomputable def c1793tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c10cc043f01003043001000c000f0033c03c01
noncomputable def c1793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc320cf343fcd300c830cd0f034330d0fc343ccd
noncomputable def c1793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1793tll c1793tlr
noncomputable def c1793trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff230fc833f233fc8ccf233cc8c0f20c3c83cf2
noncomputable def c1793trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f000fc0c3f00cfc03fe030f800fe033f80ffe
noncomputable def c1793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1793trl c1793trr
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1793t⟩
theorem c1793tll_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tll.values = true := by
  decide +kernel
theorem c1793tlr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tlr.values = true := by
  decide +kernel
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1793tll c1793tlr (by decide +kernel) c1793tll_closed c1793tlr_closed
theorem c1793trl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trl.values = true := by
  decide +kernel
theorem c1793trr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trr.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1793trl c1793trr (by decide +kernel) c1793trl_closed c1793trr_closed
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 21801353217
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccb0f23f34f0d33370323f070c13304f0100c0c010304c0d
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f0ffb3fec0fc33eccf803ecfc8ff2c0fb0fe
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 25385353217
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf300cfc003e300c830f200ff80fc10c3343001000c003f0003043ccd
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 105369297
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cffefff83fef3c803ecffb03233f7cfd0304030f030c01c304cf2
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 297369297
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40c100c3c0c30070c1
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fffe000f3fef3c803e0ff8ffe
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 425369297
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30040c103f4c0c00c0c30f0c3c0c
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cffefff803ec0c8cf2f3c83fe
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 489369297
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033ffbffe00f8cf2f3c83fef3f40c133f4c0100c3c0cf007032
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 553369297
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cbc3d33f7cfd30040c100c3c30f030c3d
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c3fe3ffbffe03f8cfe33cbcf200fbcfe
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 745369297
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fdf030c0100c0c3030300c1
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefff803ec0c8cf2f3c83fe
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 809369297
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefff83fef3c803ecffb03233f7cfd0304030f030c01c304cf2
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 873369297
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c3d33f7cfd30040c100c3c30f0330c1
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3fe3ffbffe03fb0fe33cbcf200f83fe
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 937369297
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdc0c80c100c3c0c30070c1
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330ccffe00f83fecffbffe
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 1129369297
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3307cc133f40c100c3c0c30070c1
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffb03e33cbcf200f83fe
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 1193369297
noncomputable def c1806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb0330ffbcf200f8ffec0c8cfdf3f4c0100c3c0c0304cf2
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1806t⟩
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  decide +kernel
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 105369497
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cc1f304cfd30040c100c3030f0f30c1
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03cff8ffefffb03e33cbcf200f83fe
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 233369497
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc030ffbcf200f8ffec0c8cfdf3f4c0100c3c3c0304cf2
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 297369497
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdc0c80c100c3c3c30070c1
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00cffe00f83fecffbffe
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 425369497
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033ffbffe00f8cf2f3c83fef3f40c133f7c3c00c0c3c3007032
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 489369497
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3df0f4c0100c3c30f0f00c1
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cffefff803ec0c8cf2f3c83fe
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 553369497
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f7c0100c3c3c30040c1
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cffefffbc3ef3c803e30f83fe
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 745369497
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffe00f8cf2f3c83fef3f40c133f7c3c00c3c303007032
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 809369497
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffe00f8cf2f3c83fef3f40c133f4c0100c3c3cf007032
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 873369497
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f4c0100c3c30f0f00c1
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8cfe33cbcf200fbcfe
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 937369497
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ffbcf200f8ffec0c8cfdf3f4c0100c3c3c0304cf2
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 1129369497
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ffbcf200f8ffec0c8cfdf3f4c0100c3c3c0304cf2
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 1193369497
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f4c0100c3c30f0f00c1
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef3c803e33f83fe
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 1321393217
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3307cc133f40c100c303030070c1
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcff8ffefffb03e33cbcf200f83fe
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 2665393217
noncomputable def c1820tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc304cc1f304c0100c3030c0040c1
noncomputable def c1820tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200cb03203c8ffd33f7cfdcff7ffd
noncomputable def c1820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1820tll c1820tlr
noncomputable def c1820trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe00fb03e0ff8ff2f3c83f2cfcbff2
noncomputable def c1820trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0ffff8c03303cccf
noncomputable def c1820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1820trl c1820trr
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1820t⟩
theorem c1820tll_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tll.values = true := by
  decide +kernel
theorem c1820tlr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tlr.values = true := by
  decide +kernel
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1820tll c1820tlr (by decide +kernel) c1820tll_closed c1820tlr_closed
theorem c1820trl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820trl.values = true := by
  decide +kernel
theorem c1820trr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820trr.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1820trl c1820trr (by decide +kernel) c1820trl_closed c1820trr_closed
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 3305393217
noncomputable def c1821tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c1c0f4c0100c3c30c0040c1
noncomputable def c1821tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb03203cbffdf3f73fd3ff4032
noncomputable def c1821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1821tll c1821tlr
noncomputable def c1821trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff803e0ff8ff2f3c83f2cfcbff2
noncomputable def c1821trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0ffff8c33303cccf
noncomputable def c1821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1821trl c1821trr
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1821t⟩
theorem c1821tll_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tll.values = true := by
  decide +kernel
theorem c1821tlr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tlr.values = true := by
  decide +kernel
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1821tll c1821tlr (by decide +kernel) c1821tll_closed c1821tlr_closed
theorem c1821trl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821trl.values = true := by
  decide +kernel
theorem c1821trr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821trr.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1821trl c1821trr (by decide +kernel) c1821trl_closed c1821trr_closed
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 3881393217
noncomputable def c1822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef03c3fef3c803e3ffbcfdc0c80c100c0c0133f4cf2
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1822t⟩
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  decide +kernel
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 5225393217
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fffec00f3fe00f83fe3ff8cf2f3f7032c30403030040c133f7cf2
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 5545393217
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203f4cfdf3f4c0100c0c30f0c00c1
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003303cffef3c803e0ffbffe
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 5865393217
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03070c100c0c3030040fd
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffffb033303f3fef3c803e0ff8ffe
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 7721393237
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f0ffb3fe00fb03233cb03e33040c1c304c0c00c30303004cfd
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 7721393257
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fdc00cb00c13030430fd300043001000c0300c0cc3000c1
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f3c33f03fe03ffb0ffe000fb003e303c830f20cfc803fe
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 7721393277
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf200f83fe0304cfd00c0c0c3007032
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 7721393337
noncomputable def c1829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fef03f03233c803e30040c100c000c3030cfd
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1829t⟩
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  decide +kernel
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 7721393377
noncomputable def c1830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf200f83fe0304cfd00c0c0c3007032
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  decide +kernel
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 7721393397
noncomputable def c1831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03ccf200f83fe0304cfd00c0c0c3007032
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1831t⟩
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  decide +kernel
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 7721393437
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fef03f03233c803e30040c100c3c3030f0cfd
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 7721393457
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefff803e33cbcf20ffbcfd0304cfd300403030f3c3cf007032
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 7721393537
noncomputable def c1834t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe3c03c30f20c3f4c032000f8300100304303c000c003f0003f00fc1
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1834t⟩
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  decide +kernel
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 7721393557
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c03ec0c8cf20ff80c103f4c3c00c003c3004cfd
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 9065393217
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7cc130f7c3d03070c100c30303004cc1
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cffefffbc03c0f83fe33cbcf200fb3fe
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 9705393217
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40c100c3c303004c3d
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fffef0cc3fe33cbcf200f8ffe
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 10281393217
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefffbc3e00f8c3e0ff8cf2f3f703203040303007c0133f7cf2
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 11625393217
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0ff8003003f03233c80c100c0c0133f403e
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 11945393217
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0ff8003003f03233c80c100c0c0133f403e
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 12265393217
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cc03e0ff800fc0c80fd33f4c0100c0c300304cf2
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 14121393217
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbcf200f8ffec0c8cfdf3f4c0100c3c300304cf2
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 15401393217
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbcf200f8ffec0c8cfdf3f7c0100c0c010304cf2
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 16745393217
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cbc32f0f4cfdf3f70c13304c0100c30300307cc1
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0ff3fe3ffbffe33fbcfef3c803ec0f83fe
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 17385393217
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfdc0c80c100c3c303007c3d
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffef0cfcfef3c803e33f83fe
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 18025393217
noncomputable def c1846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbcc133f7cfd03070c100c30303004cc1
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffef00c3fef3c803ec0fb3fe
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1846t⟩
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 18665393217
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffffbc330ffbcf200f8ffec0c8cfdf3f4c0100c3c300304cf2
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 20521393237
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fef0fc03ec0c8cf20ff80c1c304ccc00c300c3004cfd
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 20521393277
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fef0ff03e33c803e0ffb0c133f4c0100c0ccc0307032
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 20521393297
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd0c00400c103f0430cc000c030f000fc003cc
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcf03f003fc03fe300c830f2000f8c03f
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 20521393337
noncomputable def c1851tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00433cc0ff30300103c3030cc000c00c3000c303ccc
noncomputable def c1851tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3320fff4c032330c83cfd0fc0400c10c3f433fd
noncomputable def c1851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1851tll c1851tlr
noncomputable def c1851trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f8cff20ffc8003e0f3c8c3f2303c830f2333c833f2
noncomputable def c1851trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff3c3fcfcff3cffcf33f03ff8f03f3f0fcff3f
noncomputable def c1851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1851trl c1851trr
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1851t⟩
theorem c1851tll_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tll.values = true := by
  decide +kernel
theorem c1851tlr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tlr.values = true := by
  decide +kernel
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1851tll c1851tlr (by decide +kernel) c1851tll_closed c1851tlr_closed
theorem c1851trl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851trl.values = true := by
  decide +kernel
theorem c1851trr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851trr.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1851trl c1851trr (by decide +kernel) c1851trl_closed c1851trr_closed
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 20521393377
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc3fecff833e00fb03eccfb0323304cfd03040303330c01c304cf2
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 20521393437
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c010304cfc00c3c30f0f3cfc
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefff803ec0c8cf2f3c83fe
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 20521393477
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f4c0100c0cfcf3f3c01
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefffbc3e33cbcf200f83fe
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 20521393497
noncomputable def c1855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf200f83fe0304cfd00c0cfc3007032
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1855t⟩
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  decide +kernel
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 20521393537
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc10c3f43ffc0c00400c100ff033fc000c00ff00c3f00ffc
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf03f3c3fcf3ff000f803fe0fff4c0320c3c80ffe
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 20521393557
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fc30ff000f8c0320c3c803fe0c3f400c103f0403fc000c030fc0c00403fd
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 20521393577
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf200f83fe0304cfd00c0cfc3007032
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 20521393597
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd0fff400c103f0430fd0cff03ffc000c00ff00c3f03001
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc03ff3cffc0fff03ff8f03f0c3c8003e00ff8f0ff
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 21801393217
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33c803e0ff8cfd00c0c010307032
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 23145393217
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0cbcc1f0f4cfd03070c100c30303004cc1
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0ff3fe3ffbffe33fbcfef3c803ec0f83fe
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 23785393217
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdc0c80c100c3c303007c3d
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffef0cc3fe00f8cfef3f8ffe
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 25385393217
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f2000f833fd0fff4c032003040fc1000c00ff00c00430fd
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff0c3fcf0ff03ff80ff33c0fc03ff
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 105409397
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040cc00c00f00fc03cc
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0fe0ff8cf233f4ffdc0c803e
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 169409397
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30303f83fe33c8ffdc0c803e30f40c10f043cc00c00cc3004cfd
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 233409397
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0c0c3f203c8cf200f8cfd3ff4c0100c03cc0307032
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 425409397
noncomputable def c1867tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccc0300ccc3333f03fc0c3000c30300fc000c
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4fc130f4f3d33043c13c040c1c3073c1
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1867tll c1867tlr
noncomputable def c1867trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0f8cf2cfc8ff2c0cb3320ff73fd3ff70f2
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c3030ffb3feccf80fec3f8003
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1867t⟩
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tll.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867trl.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 489409397
noncomputable def c1868tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3000103330cc0f303f0cfc30f000c00f033c0ff0
noncomputable def c1868tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d3f0403dc0f4cc10f040c13004f01c3073c1
noncomputable def c1868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1868tll c1868tlr
noncomputable def c1868trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f203cb0f233cb0320cc8ffd0ff73fd00cb332
noncomputable def c1868trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c3fecff8303ccf80fe00fb03e0cfb0fe
noncomputable def c1868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1868trl c1868trr
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1868t⟩
theorem c1868tll_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tll.values = true := by
  decide +kernel
theorem c1868tlr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tlr.values = true := by
  decide +kernel
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1868tll c1868tlr (by decide +kernel) c1868tll_closed c1868tlr_closed
theorem c1868trl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868trl.values = true := by
  decide +kernel
theorem c1868trr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868trr.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1868trl c1868trr (by decide +kernel) c1868trl_closed c1868trr_closed
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 553409397
noncomputable def c1869tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f0103043cc00c00ccc3333cc
noncomputable def c1869tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c8cfd3f04c3d3cf4ffd
noncomputable def c1869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1869tll c1869tlr
noncomputable def c1869trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff200f83f203cb0f233cb3f2
noncomputable def c1869trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c3feccf80fec3fb3fe
noncomputable def c1869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1869trl c1869trr
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1869t⟩
theorem c1869tll_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tll.values = true := by
  decide +kernel
theorem c1869tlr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tlr.values = true := by
  decide +kernel
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1869tll c1869tlr (by decide +kernel) c1869tll_closed c1869tlr_closed
theorem c1869trl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869trl.values = true := by
  decide +kernel
theorem c1869trr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869trr.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1869trl c1869trr (by decide +kernel) c1869trl_closed c1869trr_closed
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 617409397
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032330c833fd0c3f43cfd0fff43c010fc040fcc000c003cc0c00400c1
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c0f0300ff80ffe0000c3ff2000f8c3f20c3c83cf233fc80c3e
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 745409397
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10f30c010304ff000c0cf00fc00cc
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300f80fe0ffb03233f43fd3ff4cf2
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 809409397
noncomputable def c1872tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1f0f303001cc00403cc000c0c0ccf0330c3cc
noncomputable def c1872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c830fdcc3f7f3c1fc30433c13cf07303d
noncomputable def c1872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1872tll c1872tlr
noncomputable def c1872trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff803fe30ff8c0fecc3c8003ef00fbc0fe
noncomputable def c1872trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccf3f333fccc0f33cccccf333fcccc3f33
noncomputable def c1872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c1872trl c1872trr
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1872t⟩
theorem c1872tll_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tll.values = true := by
  decide +kernel
theorem c1872tlr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tlr.values = true := by
  decide +kernel
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1872tll c1872tlr (by decide +kernel) c1872tll_closed c1872tlr_closed
theorem c1872trl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872trl.values = true := by
  decide +kernel
theorem c1872trr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872trr.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c1872trl c1872trr (by decide +kernel) c1872trl_closed c1872trr_closed
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 873409397
noncomputable def c1873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff833333c8ff200f8cfd3ff4c0100c03cc0307032
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1873t⟩
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  decide +kernel
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 1065409397
noncomputable def c1874tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff003330cc33c03f000c00f0c3c33f0
noncomputable def c1874tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf73c13f04c3dc304cc13004f0103043c1
noncomputable def c1874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1874tll c1874tlr
noncomputable def c1874trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8cf2cfc8ff2c0cb3320ff73fd3ff70f2
noncomputable def c1874trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1874trl c1874trr
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1874t⟩
theorem c1874tll_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tll.values = true := by
  decide +kernel
theorem c1874tlr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tlr.values = true := by
  decide +kernel
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1874tll c1874tlr (by decide +kernel) c1874tll_closed c1874tlr_closed
theorem c1874trl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874trl.values = true := by
  decide +kernel
theorem c1874trr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874trr.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1874trl c1874trr (by decide +kernel) c1874trl_closed c1874trr_closed
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 1129409397
noncomputable def c1875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c043cccf30c013fc00cc00c03f0cfc30cc
noncomputable def c1875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f4f3d03f73c1c304cc10f04fc1
noncomputable def c1875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1875tll c1875tlr
noncomputable def c1875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8cf2cfc8ff2c0cb3320ff73fd3ff70f2
noncomputable def c1875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1875trl c1875trr
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1875t⟩
theorem c1875tll_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tll.values = true := by
  decide +kernel
theorem c1875tlr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tlr.values = true := by
  decide +kernel
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1875tll c1875tlr (by decide +kernel) c1875tll_closed c1875tlr_closed
theorem c1875trl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875trl.values = true := by
  decide +kernel
theorem c1875trr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875trr.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1875trl c1875trr (by decide +kernel) c1875trl_closed c1875trr_closed
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 1193409397
noncomputable def c1876tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c013c043cc00c00ccc3333cc
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0c8f3d3304fc130f4cfd
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1876tll c1876tlr
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333cccc3fe03fb0fecff833e00fb03ecfcb0f233c83f23fcb33e
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1876t⟩
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tll.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tlr.values = true := by
  decide +kernel
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 1257409397
noncomputable def c1877t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff303ccc003e00ff80cf3300c830fd0f3f43001000c003cc0030430f2
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1877t⟩
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  decide +kernel
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 105409597
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c3c0c8cf200f80c133f43fc00c00fc3004ffd
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 169409597
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c130f43fc00c03f003f0c01
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ff8cf20ff4ffdc0c803e
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 233409597
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c300fb03233c80fe33f40c130f43fc00c00fc3004ffd
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 425409597
noncomputable def c1881tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fc0cf333c03f03f0cfc333000c03303cc0ff0
noncomputable def c1881tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d03f73c13f04c3dc304cc13004f0103043c1
noncomputable def c1881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1881tll c1881tlr
noncomputable def c1881trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e33cb3f23fcb032cccb3fd33f43fd3ff70f2
noncomputable def c1881trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c1881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1881trl c1881trr
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1881t⟩
theorem c1881tll_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tll.values = true := by
  decide +kernel
theorem c1881tlr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tlr.values = true := by
  decide +kernel
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1881tll c1881tlr (by decide +kernel) c1881tll_closed c1881tlr_closed
theorem c1881trl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881trl.values = true := by
  decide +kernel
theorem c1881trr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881trr.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1881trl c1881trr (by decide +kernel) c1881trl_closed c1881trr_closed
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 489409597
noncomputable def c1882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c30fc80f233c803e3ff40c133f4c0100c03fc0c07032
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1882t⟩
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  decide +kernel
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 553409597
noncomputable def c1883tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f0103043fc00c00fcc3f33fc
noncomputable def c1883tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320cc8cfd3f04c3d3cf4ffd
noncomputable def c1883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1883tll c1883tlr
noncomputable def c1883trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff200f83f203cb0f233cb3f2
noncomputable def c1883trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3feccf80fec3fb3fe
noncomputable def c1883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1883trl c1883trr
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1883t⟩
theorem c1883tll_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tll.values = true := by
  decide +kernel
theorem c1883tlr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tlr.values = true := by
  decide +kernel
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1883tll c1883tlr (by decide +kernel) c1883tll_closed c1883tlr_closed
theorem c1883trl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883trl.values = true := by
  decide +kernel
theorem c1883trr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883trr.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1883trl c1883trr (by decide +kernel) c1883trl_closed c1883trr_closed
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 617409597
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032330c833fd0c3f43cfd0fff43c010fc040ffc000c003fc0c00400c1
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303f0c000300ff80ffe0300c3ff2000f8c3f20c3c83cf233fc80c3e
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 809409597
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcf03233c803e0304cfd00c03fc3004ffd
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 1065409597
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0fe0ff8cf23ff703200f8c3d03043c10ff00300fc00fc3004cfd
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 1129409597
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303f83fe33c8ffdc0c803e30f40c10f043fc00c00fc3004cfd
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 1193409597
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f333c83f200f8cfd3ff4c0100c03fc0307032
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 1257409597
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcf03233c803e0304cfd00c03fc3004ffd
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 1321433297
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f3ccf200f83fe0304cfd00c00cc3007032
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 1321433337
noncomputable def c1891tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3030c033333000c30300cc000c
noncomputable def c1891tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf4cc13c040c1c304fc1
noncomputable def c1891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1891tll c1891tlr
noncomputable def c1891trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff200f8cf2c0cb332c3cb3f2
noncomputable def c1891trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f3feccfb0fe0ff80cf
noncomputable def c1891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1891trl c1891trr
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1891t⟩
theorem c1891tll_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tll.values = true := by
  decide +kernel
theorem c1891tlr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tlr.values = true := by
  decide +kernel
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1891tll c1891tlr (by decide +kernel) c1891tll_closed c1891tlr_closed
theorem c1891trl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trl.values = true := by
  decide +kernel
theorem c1891trr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trr.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1891trl c1891trr (by decide +kernel) c1891trl_closed c1891trr_closed
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 1321433437
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83cfc0c8cf200f8c010304c3c00c3c3003f0cfd
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 1321433497
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70c13304c0100c303003f00c1
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cc0f0f3c3fe33c803ec0fb3fe
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 1321433537
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10ff0c01030403c00c00f00fc00fc
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f83fe033ccf233f4ffdc0c803e
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 2985433217
noncomputable def c1895tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x74e03440100010b000000100400000000000c401000000359403100400042c001380d780000000000000c000000020359403000000000074e0344000042d381380d78
noncomputable def c1895tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x42de7000000135d10b7954e04e024d400046c00001d73d00010b4e0359790400001204e03592d10b79c0004e04c9442de7138138132500000401380d64b442de54001380935
noncomputable def c1895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 301148813144364829) c1895tll c1895tlr
noncomputable def c1895trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x10b7804e0355660000040001cf6cb800001001d380b360042de0000075538000012035940b0e00010b0001d37a04010b100000007020000040000002c3800042c00001cf12
noncomputable def c1895trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x10b7a04e04e0730042de00001381cc00001000074e0730042de01381381cc010b7800005dc570000004e0359404c010b7804e025c570042de813809715c00001000075dc6f
noncomputable def c1895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 4705498758862182) c1895trl c1895trr
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 78065325691741) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 6 0x4e04e00074e00004e04e03598138130138130001d300001380d65081380d01380d000007000000), (unpackWindows 4 4 6 0x42de00010b000004000000), c1895t⟩
theorem c1895tll_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895tll.values = true := by
  decide +kernel
theorem c1895tlr_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895tlr.values = true := by
  decide +kernel
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 301148813144364829) c1895tll c1895tlr (by decide +kernel) c1895tll_closed c1895tlr_closed
theorem c1895trl_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895trl.values = true := by
  decide +kernel
theorem c1895trr_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895trr.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 4705498758862182) c1895trl c1895trr (by decide +kernel) c1895trl_closed c1895trr_closed
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 3) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 78065325691741) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 3625433217
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d03f4cfd03043c100c03f0300403d
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc3f3033c0fec0c8cf200f83fe
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 5225433217
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0ff8003003f03233c80c100c0c0133f403e
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 5545433217
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0ff8003003f03233c80c100c0c0133f403e
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 6185433217
noncomputable def c1899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3fe00f80fe00cf03230f4cfd030403003c0c010f04cf2
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1899t⟩
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  decide +kernel
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 7849433217
noncomputable def c1900tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c1900tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320ff73fd3ff70fd30f4f3d03f4cfd
noncomputable def c1900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1900tll c1900tlr
noncomputable def c1900trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0f833eccf8ff2c3c8cf2cfc803e
noncomputable def c1900trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc3cff83c3cf0c0cf
noncomputable def c1900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1900trl c1900trr
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1900t⟩
theorem c1900tll_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tll.values = true := by
  decide +kernel
theorem c1900tlr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tlr.values = true := by
  decide +kernel
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1900tll c1900tlr (by decide +kernel) c1900tll_closed c1900tlr_closed
theorem c1900trl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900trl.values = true := by
  decide +kernel
theorem c1900trr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900trr.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1900trl c1900trr (by decide +kernel) c1900trl_closed c1900trr_closed
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 7913433217
noncomputable def c1901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c1901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0cb0fd30f4f3d03f4cfd
noncomputable def c1901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1901tll c1901tlr
noncomputable def c1901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe0cfb33e03f803e33cb3f23fcb03e
noncomputable def c1901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc3cff83c3cf0c0cf
noncomputable def c1901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1901trl c1901trr
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1901t⟩
theorem c1901tll_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tll.values = true := by
  decide +kernel
theorem c1901tlr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tlr.values = true := by
  decide +kernel
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1901tll c1901tlr (by decide +kernel) c1901tll_closed c1901tlr_closed
theorem c1901trl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901trl.values = true := by
  decide +kernel
theorem c1901trr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901trr.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1901trl c1901trr (by decide +kernel) c1901trl_closed c1901trr_closed
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 7977433217
noncomputable def c1902tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c1902tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0cb0fd30f4f3d03f4cfd
noncomputable def c1902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1902tll c1902tlr
noncomputable def c1902trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f833eccf803e33cb3f23fcb03e
noncomputable def c1902trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc3cff83c3cf0c0cf
noncomputable def c1902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1902trl c1902trr
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1902t⟩
theorem c1902tll_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tll.values = true := by
  decide +kernel
theorem c1902tlr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tlr.values = true := by
  decide +kernel
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1902tll c1902tlr (by decide +kernel) c1902tll_closed c1902tlr_closed
theorem c1902trl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902trl.values = true := by
  decide +kernel
theorem c1902trr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902trr.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1902trl c1902trr (by decide +kernel) c1902trl_closed c1902trr_closed
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 8105433217
noncomputable def c1903tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1780c80404580002015fa6000080400000032010117a4e9bc004582ba6f80000000060000036f018000007ae9a400459eba6f8
noncomputable def c1903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1160057da404c8007abd5fb2001eaf4045e9b7e415f27a4e92d57c982ba4b55fa60002a74002274dbad00095d36eb57c99eba4b5
noncomputable def c1903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91542017) c1903tll c1903tlr
noncomputable def c1903trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22fc03bf33800200efcae00080ae96d80021eba5b60008dbc1638045800779222c80000e0bd320000382000800016397e98007792
noncomputable def c1903trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8bf00f5d6722f95d2753c8bf0015d4f000803d759c00069b781322fc001e7588be274d9de22f95d367788be2749d4f
noncomputable def c1903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 601026988502) c1903trl c1903trr
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657271657) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x1eba0575a4eb4db80f5002adbc2ba6a74dae929d240038000), (unpackWindows 6 3 5 0x8bf117c5fa6022c0020000), c1903t⟩
theorem c1903tll_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tll.values = true := by
  decide +kernel
theorem c1903tlr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tlr.values = true := by
  decide +kernel
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91542017) c1903tll c1903tlr (by decide +kernel) c1903tll_closed c1903tlr_closed
theorem c1903trl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903trl.values = true := by
  decide +kernel
theorem c1903trr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903trr.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 601026988502) c1903trl c1903trr (by decide +kernel) c1903trl_closed c1903trr_closed
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657271657) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 8169433217
noncomputable def c1904tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133073013c040c13cc0c0100c0330ccc0301
noncomputable def c1904tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8cfd3ff70323cf40fd30f433dccf70fd
noncomputable def c1904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1904tll c1904tlr
noncomputable def c1904trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe0ffb03e0cfb33ecfc8ff2c3c8cf20fc803e
noncomputable def c1904trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0f0f3c3030f0c3330cfc3
noncomputable def c1904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1904trl c1904trr
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1904t⟩
theorem c1904tll_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tll.values = true := by
  decide +kernel
theorem c1904tlr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tlr.values = true := by
  decide +kernel
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1904tll c1904tlr (by decide +kernel) c1904tll_closed c1904tlr_closed
theorem c1904trl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904trl.values = true := by
  decide +kernel
theorem c1904trr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904trr.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1904trl c1904trr (by decide +kernel) c1904trl_closed c1904trr_closed
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 8233433217
noncomputable def c1905tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f040c1c304cc13cc0c0100c0330ccc0f01
noncomputable def c1905tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c0c8332ccc8cfd3cf40fdc3f4ffd
noncomputable def c1905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1905tll c1905tlr
noncomputable def c1905trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33ecfc8ff2c3c8cf20fc803e
noncomputable def c1905trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3c30ffb3fe0f0cfc3
noncomputable def c1905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1905trl c1905trr
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1905t⟩
theorem c1905tll_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tll.values = true := by
  decide +kernel
theorem c1905tlr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tlr.values = true := by
  decide +kernel
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1905tll c1905tlr (by decide +kernel) c1905tll_closed c1905tlr_closed
theorem c1905trl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905trl.values = true := by
  decide +kernel
theorem c1905trr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905trr.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1905trl c1905trr (by decide +kernel) c1905trl_closed c1905trr_closed
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 8297433217
noncomputable def c1906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3304fc13c040c1c3073303cc0c3000c30300cc0c01
noncomputable def c1906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb332c3c8cf233f4ffd3cf40fdc3f7032
noncomputable def c1906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1906tll c1906tlr
noncomputable def c1906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0c003c00cc03c3f83fec0f833eccfb3fe
noncomputable def c1906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00f0f0f3c33f0c30f
noncomputable def c1906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1906trl c1906trr
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1906t⟩
theorem c1906tll_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tll.values = true := by
  decide +kernel
theorem c1906tlr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tlr.values = true := by
  decide +kernel
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1906tll c1906tlr (by decide +kernel) c1906tll_closed c1906tlr_closed
theorem c1906trl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906trl.values = true := by
  decide +kernel
theorem c1906trr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906trr.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1906trl c1906trr (by decide +kernel) c1906trl_closed c1906trr_closed
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 8489433217
noncomputable def c1907tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x4de0c40100001770d1004010b000004012e0540000100400000000c4010042dc25c3600010b01770d800000000000c000000353783000000075dc3440010b1d770d80
noncomputable def c1907tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x42c001781c4b81b0001d73d00044970d4d9400115dc353652e05405dc24d4b8151d77093500010970d64b400045dc3592d2e055c25c24d4011b0001d73d
noncomputable def c1907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 202400333829917) c1907tll c1907tlr
noncomputable def c1907trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x41d770b3610b80970d5538b8150001cf120001001cf6cb8000401770b360001000002c38000435378b0e0042dc35381e442c4000007028151000001c08010b0001cf12
noncomputable def c1907trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x10b8001d771bc42e05dc25c5710b800017715c00040075dc6f00001c359444c000070d4de4710b8001cf6d5842e00000155e10b800007557842e025c25c57
noncomputable def c1907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73531413189966) c1907trl c1907trr
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1146763993201) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xd4de1d77005dc7097001d70005dc3535dc34970d5dc2497090001c0000), (unpackWindows 5 3 6 0x42e02e054010b000100000), c1907t⟩
theorem c1907tll_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tll.values = true := by
  decide +kernel
theorem c1907tlr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tlr.values = true := by
  decide +kernel
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 202400333829917) c1907tll c1907tlr (by decide +kernel) c1907tll_closed c1907tlr_closed
theorem c1907trl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907trl.values = true := by
  decide +kernel
theorem c1907trr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907trr.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73531413189966) c1907trl c1907trr (by decide +kernel) c1907trl_closed c1907trr_closed
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1146763993201) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 8745433217
noncomputable def c1908tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32010001778c8040449eba5f8011200008053e9800020100017ee9640044ae3a5f8000000006000002eef18000007ae964004482ba5f8
noncomputable def c1908tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1120057da4044e977ebd4fa71d2e3753e9d74b8dd00095d2ee9404c8007ab50001dd2c8053e98000a9d00091d2ee953ec8007ab5
noncomputable def c1908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91533825) c1908tll c1908tlr
noncomputable def c1908trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x87ae92b93e98007692000803b729800202ba4ae000800012380022eef48e0112bbf7da48920000382f4c80000e080448007692
noncomputable def c1908trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x227c03d759c89f6971d4f227c005753c00200f5d67227da5de7d80006977793227c03b733889f00009d6227c001e7580022efdd27
noncomputable def c1908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 637248686) c1908trl c1908trr
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18388836201) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x177edfba3d740ae971d697701ea00574b8aeefae971d2c0038000), (unpackWindows 5 3 5 0x113e4fa602240020000), c1908t⟩
theorem c1908tll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tll.values = true := by
  decide +kernel
theorem c1908tlr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlr.values = true := by
  decide +kernel
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91533825) c1908tll c1908tlr (by decide +kernel) c1908tll_closed c1908tlr_closed
theorem c1908trl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trl.values = true := by
  decide +kernel
theorem c1908trr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trr.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 637248686) c1908trl c1908trr (by decide +kernel) c1908trl_closed c1908trr_closed
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18388836201) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 8809433217
noncomputable def c1909tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc13cc0c0100c0330ccc0f01
noncomputable def c1909tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f43fdcff40fd3f04c3d3cf70fd
noncomputable def c1909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1909tll c1909tlr
noncomputable def c1909trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33ecfc8ff2cccb0f233c803e
noncomputable def c1909trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3f30ffb3fe0fccff3
noncomputable def c1909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1909trl c1909trr
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1909t⟩
theorem c1909tll_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tll.values = true := by
  decide +kernel
theorem c1909tlr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tlr.values = true := by
  decide +kernel
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1909tll c1909tlr (by decide +kernel) c1909tll_closed c1909tlr_closed
theorem c1909trl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909trl.values = true := by
  decide +kernel
theorem c1909trr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909trr.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1909trl c1909trr (by decide +kernel) c1909trl_closed c1909trr_closed
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 8873433217
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0cb0fd30f4f3d03f4cfd
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1910tll c1910tlr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0f833eccf8ff233c83f2cfc803e
noncomputable def c1910trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff3cff83f3cfcc0cf
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910trl.values = true := by
  decide +kernel
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910trr.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 8937433217
noncomputable def c1911tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304f3000c0330ccc0c01
noncomputable def c1911tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8ffdc0cb0fd30f4f3d03f4cfd
noncomputable def c1911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1911tll c1911tlr
noncomputable def c1911trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f833eccf803e33cb3f23fcb03e
noncomputable def c1911trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cff3cff83f3cfcc0cf
noncomputable def c1911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1911trl c1911trr
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1911t⟩
theorem c1911tll_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tll.values = true := by
  decide +kernel
theorem c1911tlr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tlr.values = true := by
  decide +kernel
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1911tll c1911tlr (by decide +kernel) c1911tll_closed c1911tlr_closed
theorem c1911trl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911trl.values = true := by
  decide +kernel
theorem c1911trr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911trr.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1911trl c1911trr (by decide +kernel) c1911trl_closed c1911trr_closed
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 9001433217
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f3c3f203c8cf200f8cfd3ff430100c0c010307032
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 11945433217
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8cc320f3f433fd0fff43f01003043001000c00c300f00430fd
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf00ff80ffe03c0c3ff2000f8c3f20c3c83cf233fc80c3e
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 12585433217
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f4333d0fcf430fd0030403c1000c00cf00c004303d
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c0f330033c0ccf033f803fe0c3c8003e003f80333
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
