import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c1787M : Machine 4 := unpackMachine4 15643847207
noncomputable def c1787tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cb3c32c30c8cc32f30cb30313c0c700310000000310c0c40c32
noncomputable def c1787tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c8c0f23cccbf332003cbc3320cccb0332ff0c8033230ccb3332
noncomputable def c1787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1787tll c1787tlr
noncomputable def c1787trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f3303f033830cecc33800cec0338c30e00c3b030ef0c38c0ce
noncomputable def c1787trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff303fc00fcc03ff00ff30c33c30fc0c3fcc0cc0c30c30ff0c3
noncomputable def c1787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62211) c1787trl c1787trr
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1787t⟩
theorem c1787tll_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tll.values = true := by
  decide +kernel
theorem c1787tlr_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tlr.values = true := by
  decide +kernel
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1787tll c1787tlr (by decide +kernel) c1787tll_closed c1787tlr_closed
theorem c1787trl_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787trl.values = true := by
  decide +kernel
theorem c1787trr_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787trr.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62211) c1787trl c1787trr (by decide +kernel) c1787trl_closed c1787trr_closed
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 15771847227
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7f31f3c403100003000033c31
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fcfce03c830e3338c03
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 15771847247
noncomputable def c1789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7f31f3c7c31000000c00c4331
noncomputable def c1789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fcfce03c830e3338c03
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tl.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tr.values = true := by
  decide +kernel
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 15771847267
noncomputable def c1790t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30c0fc30ce003c8030e0cc0cf031030c8030c000000c0c000c40332
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1790t⟩
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  decide +kernel
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 15771847287
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f3c7ff100cbc31000000c00c7f31
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fcc033338fce000c303
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 15771847327
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf0330fcfce0c38cce300c032f3c7ff1f0c40000030031fcc40f2
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 15771847347
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf0330fcfce0c38cce300c032f3c7ff1f0c40000030031fcc40f2
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 15771847387
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcbcf1ffc7c31000000c00c7f31
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fc0030c38cce3f38c03
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 15771847467
noncomputable def c1795tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf7a9527d47bde02c9f5000781327d4001ea549f5000026d279c00000000400000295279c00010549e700f780b27d4
noncomputable def c1795tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f5680002817bdf6849f500f796d27d47bde5b49f50007da127d4001f0549f500f7c1527d47bdf0549f500f7da127d4
noncomputable def c1795tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128065406932) c1795tlll c1795tllr
noncomputable def c1795tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x294a53e000004da079efa8005b36000e0026cd8000414a38201da000122400000453820000a528e0800026d0382
noncomputable def c1795tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf7da0a53e7bdf05294f80005a0a53e001f68294f8007c14a53e03dea5294f9ef7a94a53e000105294f80f7c14a53e
noncomputable def c1795tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2056561982) c1795tlrl c1795tlrr
noncomputable def c1795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1795tll c1795tlr
noncomputable def c1795trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7c14aaca001ea52ab280f7a94aaca7bdea52ab29ef78005aca001e5b414f80f796d053e7bde5b414f80f78009aca
noncomputable def c1795trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf780b68567bde5b42b29ef780b6aca001e04dab29ef7da0aaca7bdf052ab28007da0aaca03df682ab280f796d0aca
noncomputable def c1795trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66506238666) c1795trll c1795trlr
noncomputable def c1795trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1efac14a92b7beaa52a4ac003c14a92b03eb052a4ac003a94a92b7bea0001a5c00380026977bea0001a9c0faa94a92b
noncomputable def c1795trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ea002656c00381369437bea001656defa96d092b03eb682a4adefada0a92b03ea5b424adefa80b6943
noncomputable def c1795trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033939243) c1795trrl c1795trrr
noncomputable def c1795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128022825046) c1795trl c1795trr
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128116491582) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x9b00b62da1682a0a5294a001200140010000), (unpackWindows 6 3 5 0x1efabdef03de003c0038000), c1795t⟩
theorem c1795tlll_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tlll.values = true := by
  decide +kernel
theorem c1795tllr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tllr.values = true := by
  decide +kernel
theorem c1795tll_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128065406932) c1795tlll c1795tllr (by decide +kernel) c1795tlll_closed c1795tllr_closed
theorem c1795tlrl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tlrl.values = true := by
  decide +kernel
theorem c1795tlrr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tlrr.values = true := by
  decide +kernel
theorem c1795tlr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2056561982) c1795tlrl c1795tlrr (by decide +kernel) c1795tlrl_closed c1795tlrr_closed
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1795tll c1795tlr (by decide +kernel) c1795tll_closed c1795tlr_closed
theorem c1795trll_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trll.values = true := by
  decide +kernel
theorem c1795trlr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trlr.values = true := by
  decide +kernel
theorem c1795trl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66506238666) c1795trll c1795trlr (by decide +kernel) c1795trll_closed c1795trlr_closed
theorem c1795trrl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trrl.values = true := by
  decide +kernel
theorem c1795trrr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trrr.values = true := by
  decide +kernel
theorem c1795trr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033939243) c1795trrl c1795trrr (by decide +kernel) c1795trrl_closed c1795trrr_closed
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128022825046) c1795trl c1795trr (by decide +kernel) c1795trl_closed c1795trr_closed
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128116491582) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 15771847527
noncomputable def c1796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10cc7f31f3c403100000c000f3c31
noncomputable def c1796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fcfce03c830e3338c03
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  decide +kernel
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 15771847567
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf0330fcfce0c38cce300c032f3c7ff1f0c400000f0031fcc40f2
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 15771847587
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32fcc7cf1ffc4031000030000f3c31
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0c330fcc030c38cce3f38f03
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 15835855207
noncomputable def c1799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x37cf1ffc7c31000030000c7f31
noncomputable def c1799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fcfce03c830e3338c03
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tl.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tr.values = true := by
  decide +kernel
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 15835895207
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf0330fcfce0c38cce300c032ffc400dfcc400000c7c31f3c40f2
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 15835975207
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dfcc7cf1ffc7c3100000c000c4331
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf0330fcfce03c830e3338c03
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 16091863207
noncomputable def c1802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc7cf10fc40f1ccc7f31c3c7c3100c7031f300000f003f00ff00331
noncomputable def c1802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cbfcd00c83cdc337ccdcf37f0dcc34f0df03400dc034c0d0c340cd
noncomputable def c1802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1802tll c1802tlr
noncomputable def c1802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3830ecc38c0e003b00ef038ff20fcb3f233cbc3203cb0f2f3cbff2
noncomputable def c1802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33fff33f0ccf33ff38ccef338fce30ccc3f
noncomputable def c1802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1802trl c1802trr
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1802t⟩
theorem c1802tll_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tll.values = true := by
  decide +kernel
theorem c1802tlr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tlr.values = true := by
  decide +kernel
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1802tll c1802tlr (by decide +kernel) c1802tll_closed c1802tlr_closed
theorem c1802trl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802trl.values = true := by
  decide +kernel
theorem c1802trr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802trr.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1802trl c1802trr (by decide +kernel) c1802trl_closed c1802trr_closed
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 16091871207
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c323f0c80c323cc37f30d0f0c8f0310cc37f0c000000f0c0000c7330d
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0fcf333cc3383333fccccc30ef0c3bc0f2003c8c0f200c3830ce
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 16091903207
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff10037c31fcc7cf1f303fc00003c00fc00031
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcc333cccc3f0c38cce3c3403203c8fce
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 16091911207
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff13037c31fcc7cf1f303fc00003c00fc00031
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcc333cccc3f0c38cce00c80f20038fce
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 16091935207
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7c31fcc7cf1f303fc00003c00fc00031
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcc333cccc3f0c38cce3cf403203c8fce
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 16091943207
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7c31fcc7cf1f303fc00003c00fc00031
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcc333cccc3f0c38cce3cf403203c8fce
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 16091951207
noncomputable def c1808tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe04caf54003ba12bd53dd602caf54000000228101da000122577580b2bd501ea0026582eba9710938baea0016582ebac1d09380000000040007ac1d093801ea5c424e2eb68000281
noncomputable def c1808tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ef883a0baebbe20e82e01eee83a0b8000620e81e000004e207aebbba0e82e00009c40e08000004538200010740e08f75e212bd55dd6e84af54003e212bd55dd7884af540003a0e81e
noncomputable def c1808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062394211285) c1808tll c1808tlr
noncomputable def c1808trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5dd70741d78003971075e000f0741d7807b97105cabaee5c41728f75c1d075e01ef074172aebb80055ca01ee00257297758005c36baee02e20b8f758005c36000e00270daebbc1d05ca
noncomputable def c1808trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x177580b8ac3000e04e2b0d775e20eac3000f883ab0cf75e20eac33dd602e2b0c003ba0eac33dd6e83ab0c00380026975dd65c41d7977580006973dd60001a9d775ba0eac3
noncomputable def c1808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062357501790) c1808trl c1808trr
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33152534574) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x9c00b82e2107431073a0e001200140010000), (unpackWindows 6 3 5 0x2ebb80f75dd67bac0038000), c1808t⟩
theorem c1808tll_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tll.values = true := by
  decide +kernel
theorem c1808tlr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tlr.values = true := by
  decide +kernel
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062394211285) c1808tll c1808tlr (by decide +kernel) c1808tll_closed c1808tlr_closed
theorem c1808trl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808trl.values = true := by
  decide +kernel
theorem c1808trr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808trr.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062357501790) c1808trl c1808trr (by decide +kernel) c1808trl_closed c1808trr_closed
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33152534574) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 16091983207
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4f3dfcf4c3d0fc7ff1f0f7f3100c7c31f300000f003f00ff03cf1
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcf333f38c3330fc30e03c83f2fff7cfd0ff4ffd00c8cce
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 16091999207
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7c31fcc7cf1f303fc00003c00fc00031
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3330fcf3f3338fce00c80f20c38c33
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 16155847207
noncomputable def c1811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3cccc3f3f3830e3338c3300cbcf1ffc7c310000031fcc40f2
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1811t⟩
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  decide +kernel
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 16219847207
noncomputable def c1812tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d1878000268c38200012649878000519261e01d600012240000045382000000004022f5800028100000008a04000324c382
noncomputable def c1812tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c5ec93251807880b463e8be202d18f8003b24c9468be326498f8078d19263e7c5e00168b80038009a2e01e326498fa2f8d19263e
noncomputable def c1812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037100407342) c1812tll c1812tlr
noncomputable def c1812trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7c5e000165e2f8968c7ca8be20015f4807880097d201e2c931f2a2f8b24c7ca000e5a32518f17968c9467c5e5a32518078968c7ca
noncomputable def c1812trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe04d22cdf17d1928b33c5e02d22cdf1780b48b37c5f264a2cc003d1928b33c5e000169c003c9928b33c5f264a2ccf17d1928b3
noncomputable def c1812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533719) c1812trl c1812trr
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136664754502) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x9a00b4a3252648b46324c001200140010000), (unpackWindows 6 3 5 0x22f880f17c5e78bc0038000), c1812t⟩
theorem c1812tll_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tll.values = true := by
  decide +kernel
theorem c1812tlr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tlr.values = true := by
  decide +kernel
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037100407342) c1812tll c1812tlr (by decide +kernel) c1812tll_closed c1812tlr_closed
theorem c1812trl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trl.values = true := by
  decide +kernel
theorem c1812trr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trr.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533719) c1812trl c1812trr (by decide +kernel) c1812trl_closed c1812trr_closed
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136664754502) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 16283847207
noncomputable def c1813tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13261e3bde00164b8000264c382000108418780004a1061e01d60001224000004538200000000401ef5800028100000008a04000420c382
noncomputable def c1813tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3965083e01de59420f8077ca1083e3bdf28420f9ef7ca1083e3bdf08420f9ef7c21083e000e00264b8003c21083e01df08420f8003ca1083e
noncomputable def c1813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128022100270) c1813tll c1813tlr
noncomputable def c1813trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x381327b301df0841f0cef780005a7000f0841ecc003ca107b37bde02ca0f9ef780005977bde59420f807780b283e3bde02ca0f80038002597
noncomputable def c1813trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef780057cb01de0025f2def796507c33bde02c9f0def780b27c37bdf2841f0c07796507c37bdf0841f0c077ca107c33bdf2841f0cef796507c3
noncomputable def c1813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028579723203) c1813trl c1813trr
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028533848126) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x132016459425084210001200140010000), (unpackWindows 5 3 5 0x3def3bde03bc0038000), c1813t⟩
theorem c1813tll_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tll.values = true := by
  decide +kernel
theorem c1813tlr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tlr.values = true := by
  decide +kernel
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128022100270) c1813tll c1813tlr (by decide +kernel) c1813tll_closed c1813tlr_closed
theorem c1813trl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813trl.values = true := by
  decide +kernel
theorem c1813trr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813trr.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028579723203) c1813trl c1813trr (by decide +kernel) c1813trl_closed c1813trr_closed
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028533848126) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 16411847227
noncomputable def c1814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331fcc40cc00c7c310f0000c0000300030030c
noncomputable def c1814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcc333cccc3f0c38cceffc403203c8fce
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1814t⟩
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tl.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tr.values = true := by
  decide +kernel
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 16411847327
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7f31f3c403100003000333c31
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3330fcfce03c830e3338c33
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 16411847347
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7f31f3c7c3100000cc00c4331
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3330fcfce03c830e3338c33
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 16411847387
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10cc7f31f3c403100000c00333c31
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccf3330fcfce03c830e3338c33
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 16411847487
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf3330fcfce0c38cce30cc032f3c7ff1f0c400003f0031fcc40f2
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 16411847527
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10cc7f31f3c403100003c003f3c31
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3330fcfce03c830e3338c33
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 16411847587
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10cc7f31f3c403100003c003f3c31
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3ccc3f330fcfce03c830e3338c33
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 16475895207
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x337cf1ffc7c31000030000c7f31
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3330fcfce03c830e3338c33
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 16475975207
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdfcc7cf1ffc7c3100003c000c4331
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3330fcfce03c830e3338c33
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 16603935207
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7c31fcc7cf1f303fc00003c00fc00031
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3330fcf3f3338fce00c80f20c38c33
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 15455047207
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf10cc7f3133c403100000c00f03c31
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c0cc3f0cfc3ceffc40f23338fce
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
noncomputable def c1825M : Machine 4 := unpackMachine4 15583055207
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc30ff03c0c30ce00f38303f003c830f13c034003100003c0003c0c403f2
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 15583135207
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc30ff03c0c30ce00f38303f003c830f13c0f4003100003f0003c0c403f2
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 15647055207
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce0c3c4300d003c8303100000c000000c4f031
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff000fc303f00cfc00c300f38030303c0c03c3
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 15647135207
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc00ff00f0c03ce03c0c303f003c830f10c0f4003100000f0003c0c430ce
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 15775047207
noncomputable def c1829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfcfce33383ce0c0fff1f3c4ff1fcc400000c7c3133c40f2
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1829t⟩
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  decide +kernel
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 15839047207
noncomputable def c1830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfcfce33383ce0c0fff1f3c4ff1fcc400000c7c3133c40f2
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  decide +kernel
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 16095055207
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7c310cc7f310f00fc000000c03300031
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33330fc33f33383ceffc430d03c8fce
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 16095071207
noncomputable def c1832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ff1c0c7c3133c4fc0ff00cc00003c00f300031
noncomputable def c1832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf2ff3703203c8f0dfc3430d3037c0dcc37ccd
noncomputable def c1832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1832tll c1832tlr
noncomputable def c1832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33cf38fceff38ccef33b00e0fcb3f2c3383ce
noncomputable def c1832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fff33f3cfff3f30ffc3fccccf33fccc33f
noncomputable def c1832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1832trl c1832trr
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1832t⟩
theorem c1832tll_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tll.values = true := by
  decide +kernel
theorem c1832tlr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tlr.values = true := by
  decide +kernel
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1832tll c1832tlr (by decide +kernel) c1832tll_closed c1832tlr_closed
theorem c1832trl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832trl.values = true := by
  decide +kernel
theorem c1832trr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832trr.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1832trl c1832trr (by decide +kernel) c1832trl_closed c1832trr_closed
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 16095095207
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1fcc4cf1f3c40310000cc03f03c31
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccc3f0cfc3ce0c340f23338fce
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 16095111207
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc7cf13fc7f3100c7c3133c4fc03303cc03c000003003c00fc03fc0
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfc33300ccc333ccc3ce0038cce00c8c0d0c34f0d03c8fce
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 16095151207
noncomputable def c1835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3133c4fc00003c003300031
noncomputable def c1835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbffdf0c833dffc4c3df0f7cfd
noncomputable def c1835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1835tll c1835tlr
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cffc333f3bfcef338ff2f038cce0f38333
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1835t⟩
theorem c1835tll_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tll.values = true := by
  decide +kernel
theorem c1835tlr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tlr.values = true := by
  decide +kernel
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1835tll c1835tlr (by decide +kernel) c1835tll_closed c1835tlr_closed
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 16095175207
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4331fcc4cf13f0003100000c03303c31
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33330fc33f33383ceffc433d03c8fce
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 16223135207
noncomputable def c1837t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff0c0fc033f00f3833f20c3380f33fc0f430f13c0f4003100003f0003c0c400f2
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1837t⟩
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  decide +kernel
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 16287135207
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff0c0fc033f03ccc30ce00f3833f3fc0f430f13c0f4003100003f0003c0c400f2
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 16415047207
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1fcc4cf1f3c7c3100000c000c4331
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfcfce03c8cce0f38333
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
noncomputable def c1840M : Machine 4 := unpackMachine4 16479055207
noncomputable def c1840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03430f1033c43cf1000c4f03100003c000f0f00ff31
noncomputable def c1840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc303f00cfc30ff0f33803ce003c803f20c3380f33
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1840t⟩
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  decide +kernel
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 16479135207
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d0c3c40cf10f3c4003100003f000fcf00f031
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff0c0fc033f0c3fc03ce003c803f20c3380f33
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1841t⟩
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tl.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tr.values = true := by
  decide +kernel
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 16543047207
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfcfce33383ce0ccfff1f3c4ff1fcc400000c7c3133c40f2
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 16607047207
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f3c4ff1ffc7f310000031f0c4cf1
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc0f30f38fce0ccc3f3
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 16485447287
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c8cf130c7c31f3c7ccc00c7c0c0000c0c3333031
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ff0333ffbffec0ffcfe0ffb0fef3c80fe33fb3fe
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
noncomputable def c1845M : Machine 4 := unpackMachine4 15397447327
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0c40f233fbc0c000000c3030031
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 15397599347
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c8cfe30ffc310003c0c00c4c3d
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 15397599367
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc0f230f8cfe00c7c310003c00f030c3d
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 15397519427
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccfe03c80fef3f8c0d30c7c31f0f0000f000c3c00c7c0d
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 15397599427
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fccfef3f80fff0f7c3130f7c3c0003c0000c40f2
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 15397447527
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcfcf0cfc00003c0f0f3cfc
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f33f8ffe30ffff10cc7f31f3c40f2
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 15397599547
noncomputable def c1851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03c8cfe30ffc310003c3c00c4cfd
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1851t⟩
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  decide +kernel
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 15787847327
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330fccfe03cbc3ef3f8031f0c4c0c000000cf033c32
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 15787847387
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc31f0c80310000c0cf030c31
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffcfef0f80fe33fbc03
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 15787847527
noncomputable def c1854tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0f0fcfc3f3f03c000000fc03c0f030fc
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c7fffc000c43ffc3cff3f3fc03ff0fffc
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1854tll c1854tlr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f8f03efc0f800f23cfc4fff1fc0c80cf2
noncomputable def c1854trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfff0030c0fcfffe3cffbf3fe0fffbfffe
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1854t⟩
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tll.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlr.values = true := by
  decide +kernel
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trl.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trr.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 16107983207
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfdf0c43f10003c0000c4c3d
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffcfef0ccc3f0fcbc3efff7c3203c8cfe
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 16107999207
noncomputable def c1856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffc3333fbcfe30fc0f2f0f7c32f0c4000f00003130f7c3e
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1856t⟩
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  decide +kernel
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 16427847327
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x79800058901e76b516240000002281000e9a5ad90003be96b6400016a08a04f98d2cfa3401f204d2d10f988009a1c000000004000005ad410000014b5a87007cd9f4b44
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc5a9a59f6f316be967dbcc4e000120c0038002997000f6a0a65c003800bcce000f6a2f33807c80008ae00000114e08000504538201f36b522b8f98d2d66d2
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071728558978) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14b59f4b2696b5a967d009a52cf00136a080010000), (unpackWindows 4 3 5 0x1f27cc40038000), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071728558978) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 16427847367
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0c80f233c80310000cccf333c31
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fccfe0cf8f3efcfbcfe
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 16427847387
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf1f0c80f200c7c310000cccf330cf1
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30fc33f3cffffef3f83fe3ffbc33
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 16427847527
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f13c0c40f31ffff03ffc3fff00031fcff033fc3cff0f0fc000000fc0fc3f00ffc
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ffc0cc303f3fffbf3fe0fffbfffefc3fbf03e0c3f80cf2fc0c800f23c0f8f3fe
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 16427847567
noncomputable def c1861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ffffbc330ff8cfef3f8ffe03cbc31f0cbcfc0000cfc00c7c3e
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1861t⟩
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  decide +kernel
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 15413447227
noncomputable def c1862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0c40f233f83cc000000c0330031
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1862t⟩
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  decide +kernel
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 15413471247
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4331fcc7cf10f3003100000c00f03c31
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3fe3ff8c3f0cf80fe0f340f200f8cfe
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 15413559247
noncomputable def c1864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f233fbc3100003cc00c40fd
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1864t⟩
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  decide +kernel
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 15413447267
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcffe30fccfe03c80fe0ffbcf10cc7f3100c40000f003ccf0c7ff1
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 15413455287
noncomputable def c1866tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4aec4e551a64000000000228104aec0013955004aec4e53955004aec00051a64000008e53991c0000000a39548000000000010004aec00000100000000013991c00000caa39548
noncomputable def c1866tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xefcaa394a9bb28f001394a9bb28f4e5394a9000ef00a394a900257000006250025700a39625000005472a281000ef00000489bb28f0000048900257caa39625
noncomputable def c1866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 343057025) c1866tll c1866tlr
noncomputable def c1866trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x754729cbe95d9402729cbe95d94ca729cbe0000714729cbe000008e5453820000700009cbe002570272a8b100257ca72a8b1000000004538295d9400009cbe
noncomputable def c1866trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1254729be795d94ca72a7c70001200009be70001214729be7000075472a79795d94000027c7000124e551cde0000700002797000071472a79795d940272a7c7
noncomputable def c1866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 77309746398) c1866trl c1866trr
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2572685420721) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 4 5 0xcaa3900a394e539001394e551000515472a1472aca72a0272a5472914729ca72902729000090000200000), (unpackWindows 6 4 5 0x25795d940001204aec0000700000), c1866t⟩
theorem c1866tll_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866tll.values = true := by
  decide +kernel
theorem c1866tlr_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866tlr.values = true := by
  decide +kernel
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 343057025) c1866tll c1866tlr (by decide +kernel) c1866tll_closed c1866tlr_closed
theorem c1866trl_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866trl.values = true := by
  decide +kernel
theorem c1866trr_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866trr.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 77309746398) c1866trl c1866trr (by decide +kernel) c1866trl_closed c1866trr_closed
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2572685420721) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 15413511287
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c37f31f3c7ff100c7c3100000c00f30331
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfc0ff0cf8cfe3f340f200f8ffe
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 15413519287
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c0df3c7f3133c4ff10cc4c31f0c43cc00003c000c4f31
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc33f00fcc3f3cfccfe0ff80f23334fcd03f8ffe
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 15413535287
noncomputable def c1869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f233f8c3f00c7c310003c000f30c3d
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1869t⟩
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  decide +kernel
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 15413599287
noncomputable def c1870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c8cfe30ffc3100003cc00c4c3d
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1870t⟩
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  decide +kernel
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 15413447327
noncomputable def c1871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccfeffc40f23ffbc31fcc43cc000030000c7cf1
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1871t⟩
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  decide +kernel
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 15413447347
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccfeffc40f23ff8331fcc403100003ccf0c7cf1
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 15477447367
noncomputable def c1873tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333c0c03330c03030c00003000cc003c0
noncomputable def c1873tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc4c31f0c43313f33fccf3303cccf30031
noncomputable def c1873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1873tll c1873tlr
noncomputable def c1873trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e03f80f20cf8f3e0cc8f32ffc4c32f0cbf32
noncomputable def c1873trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffcc33f0ffc3f00ff03f3f8ffefff8cc3
noncomputable def c1873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1873trl c1873trr
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1873t⟩
theorem c1873tll_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tll.values = true := by
  decide +kernel
theorem c1873tlr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tlr.values = true := by
  decide +kernel
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1873tll c1873tlr (by decide +kernel) c1873tll_closed c1873tlr_closed
theorem c1873trl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873trl.values = true := by
  decide +kernel
theorem c1873trr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873trr.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1873trl c1873trr (by decide +kernel) c1873trl_closed c1873trr_closed
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 15797447367
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbf31f3c7ff10f30031000000c0c33c31
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f330cfc330fcc0303c8cfe3ff8f03
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 15925447367
noncomputable def c1875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10cc7f31f3c403100000c00f33c31
noncomputable def c1875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfc330fcffe03c833e33f8cc3
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1875t⟩
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tl.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tr.values = true := by
  decide +kernel
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 15989447367
noncomputable def c1876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7f3133c7cf100c7c3100003c00f30331
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcfc330fc33f0ff8ffe0cc80f233f8cc3
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1876t⟩
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 16117447367
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f31f3c7fcc00c7c310333ccc0003c0cfc303cc
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccf33fccc3f3cf8cfe0cc80f230f8ffe
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 16245447367
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43320cc7f31f3c4fcc00c4ccc00000c00f33c31
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffffe33ccff333fbcfef0f833efcf8ffe
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 16437447367
noncomputable def c1879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfe33ccff3f0c433200003cc00c40f2
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1879t⟩
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  decide +kernel
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 16565447367
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10cc7f31f3c403100003c00f33c31
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcff330fcffe03c8cfe0ff8cf3
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 15477447387
noncomputable def c1881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc30330fccfeffc40f23ffbf31f0c43310f3000003003c000c7cf1
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1881t⟩
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  decide +kernel
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 15797447387
noncomputable def c1882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcffe03c8cfe0c0ff31f3c403100003ccf0c7ff1
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1882t⟩
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  decide +kernel
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 15861447387
noncomputable def c1883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcffe03c8cfe0c0ff31f3c403100003ccf0c7ff1
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1883t⟩
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  decide +kernel
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 15925447387
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10cc7f31f3c403100000c00f33c31
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c0cf0330fcffe03c803e33f8c03
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 15989447387
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f000ccfe3ff8303ffc7f31f3c403100003ccf0c40f2
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 16181447387
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf10cc7f3133c403100003c00f33c31
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fc3feffc40f233f8ffe
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 16437447387
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cccc3f33fbff103c8ffefcc7c310cc43cc00000c000c7cf1
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 16565447387
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcffe03c8cfe0ccff31f3c403100003ccf0c7ff1
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 16629447387
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f0ccccfe3ff80f3ffc7f31f3c403100003ccf0c40f2
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 15413511427
noncomputable def c1890tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f00c00003c00fc03cc0
noncomputable def c1890tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7ffc00c43fc03f0cfcf3f0ffc
noncomputable def c1890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1890tll c1890tlr
noncomputable def c1890trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f0dfc34c0dfcc7cf1ffc7c0d
noncomputable def c1890trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffffe30ffcfe30fbc3e33f8ffe
noncomputable def c1890tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1890trl c1890trr
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1890t⟩
theorem c1890tll_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tll.values = true := by
  decide +kernel
theorem c1890tlr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tlr.values = true := by
  decide +kernel
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1890tll c1890tlr (by decide +kernel) c1890tll_closed c1890tlr_closed
theorem c1890trl_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890trl.values = true := by
  decide +kernel
theorem c1890trr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890trr.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1890trl c1890trr (by decide +kernel) c1890trl_closed c1890trr_closed
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 15413519427
noncomputable def c1891tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fc0f0f3cc00003c00fc003c0
noncomputable def c1891tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4c31f0c7ffcf3f03fc3ff0031
noncomputable def c1891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1891tll c1891tlr
noncomputable def c1891trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f0dfc34c0dfcc7cf1ffc7c0d
noncomputable def c1891trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3ff0ffffe33fbcfe3ff803f
noncomputable def c1891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1891trl c1891trr
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1891t⟩
theorem c1891tll_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tll.values = true := by
  decide +kernel
theorem c1891tlr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tlr.values = true := by
  decide +kernel
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1891tll c1891tlr (by decide +kernel) c1891tll_closed c1891tlr_closed
theorem c1891trl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trl.values = true := by
  decide +kernel
theorem c1891trr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trr.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1891trl c1891trr (by decide +kernel) c1891trl_closed c1891trr_closed
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 15413599427
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc0003c00f0f3cfc
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30fc0ff33fccfe30f7c3d03cbcfe
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 15413471447
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe30fcccd03cb03e00c7c310000cc00ff030d
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 15413511447
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc403100000c00ff3c31
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcffe30fc33e3334fcd03c8cfe
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 15413519447
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7f3133c7cf100c7c3100003c00ff0331
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3ff8c3f0cfccfe3334fcd03c83fe
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 15413559447
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfef3f40f2f3f8031f0c4ffc00003fcfff0cfd
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 15413599447
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03c8cfe30ffc3100003fc00c4cfd
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 15413447467
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03c8cfe00c40000ff3c31
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 15413455487
noncomputable def c1899t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc00f20c3f8303f000c4f03100003c00000ff0f00d
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1899t⟩
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  decide +kernel
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 15413511487
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc0f230f8cfe00c7c3100000fc0ff3c0d
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 15413519487
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03c8cfe30ffc3100003fc00c7c0d
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 15413535487
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff33fbc3d03cbcfef0c7ffc00c43fc0003c003ff0c3d
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 15413599487
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03c8cfe30ffc3100003fc00c7c3d
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 15413447527
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f33fbff103c8ffefcc7c310cc43fc00003c000c7cf1
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 15413511547
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dfc37cf10fc7ff100c7c3100000fc0ff3f31
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffe30fcf3f30f8f3eff340f20fc8cfe
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 15413519547
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd0fc7ff1f037c3100003fc00c7cf1
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fcffe03c83f233f8c3f
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 15413551547
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff4f3fd03ff4f0fd3c0c40ff10cff4fffc03ff03ffc0cff000003c3f003fc3cff00031
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0c0fc33ff3fffbf3fe0fffbfffe0cff8f0fefc3fbf03e003c80ff20c3f8f3fe
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 15413599547
noncomputable def c1908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff33f80f20fc8c3ff3f43f1f0f403100003fcf0c7ffd
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1908t⟩
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  decide +kernel
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 15413471567
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf23c337f0cd3cc34330dccc37f30d000c4c3fcf0ff3f0c000000f0c000ff0f031
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ffcc0ff30fe0c0fc33fff00f8fff2fffc83ff2f03c80ff2cffc830fe
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 15413511567
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0df337cf1ffc7c0d00c7c3100000fc0ff3f31
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff3cf8cfe03c83f230f8ffe
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 15413519567
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337ff1f037c3100003fc00c7cf1
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fcffe03c83f233f8c3f
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 15413551567
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd3fff400313c0c4f0fd3cff00ffc00000f0fc00ff0fffc
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc3ffeffff8303ffc3f833fe03fcbf03e0c3fbf3fe
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
