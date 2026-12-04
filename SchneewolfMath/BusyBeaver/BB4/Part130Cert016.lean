import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c1807M : Machine 4 := unpackMachine4 835907437
noncomputable def c1807tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f03f0cfc303cf0c00f000c303030c30f0
noncomputable def c1807tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070c13307cc13ff3ffc33f3cfccff00c1
noncomputable def c1807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1807tll c1807tlr
noncomputable def c1807trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c334ccd3f07fc10337ccd
noncomputable def c1807trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3fc38cce0c3b30e3c38fce
noncomputable def c1807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1807trl c1807trr
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1807t⟩
theorem c1807tll_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tll.values = true := by
  decide +kernel
theorem c1807tlr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tlr.values = true := by
  decide +kernel
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1807tll c1807tlr (by decide +kernel) c1807tll_closed c1807tlr_closed
theorem c1807trl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807trl.values = true := by
  decide +kernel
theorem c1807trr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807trr.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1807trl c1807trr (by decide +kernel) c1807trl_closed c1807trr_closed
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 835931437
noncomputable def c1808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f03f0cfc303cf0c00f000c303030c30f0
noncomputable def c1808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070c13307cc13ff3ffc33f3cfccff00c1
noncomputable def c1808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1808tll c1808tlr
noncomputable def c1808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c3f4cfd3f07fc103f7cfd
noncomputable def c1808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3fc38cce0c3b30e3c38fce
noncomputable def c1808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1808trl c1808trr
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1808t⟩
theorem c1808tll_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tll.values = true := by
  decide +kernel
theorem c1808tlr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tlr.values = true := by
  decide +kernel
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1808tll c1808tlr (by decide +kernel) c1808tll_closed c1808tlr_closed
theorem c1808trl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808trl.values = true := by
  decide +kernel
theorem c1808trr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808trr.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1808trl c1808trr (by decide +kernel) c1808trl_closed c1808trr_closed
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 835939437
noncomputable def c1809tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c1809tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc1fff3c01f3f33fc3ff00c1
noncomputable def c1809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1809tll c1809tlr
noncomputable def c1809trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0bcfd0c0b30203f70fdff04c3df0f4cfd
noncomputable def c1809trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfccfce03cf0f33c3bf0ef03830ecc38cce
noncomputable def c1809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1809trl c1809trr
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1809t⟩
theorem c1809tll_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tll.values = true := by
  decide +kernel
theorem c1809tlr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tlr.values = true := by
  decide +kernel
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1809tll c1809tlr (by decide +kernel) c1809tll_closed c1809tlr_closed
theorem c1809trl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trl.values = true := by
  decide +kernel
theorem c1809trr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trr.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1809trl c1809trr (by decide +kernel) c1809trl_closed c1809trr_closed
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 835947437
noncomputable def c1810tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f03f0cfc303cf0c00f000c303030c30f0
noncomputable def c1810tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070c13307cc13ff3ffc33f3cfccff00c1
noncomputable def c1810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1810tll c1810tlr
noncomputable def c1810trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f023038302cc08f02c3f4cfd3f07fc103f7cfd
noncomputable def c1810trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3fc38cce0c3b30e3c38fce
noncomputable def c1810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1810trl c1810trr
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1810t⟩
theorem c1810tll_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tll.values = true := by
  decide +kernel
theorem c1810tlr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tlr.values = true := by
  decide +kernel
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1810tll c1810tlr (by decide +kernel) c1810tll_closed c1810tlr_closed
theorem c1810trl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810trl.values = true := by
  decide +kernel
theorem c1810trr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810trr.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1810trl c1810trr (by decide +kernel) c1810trl_closed c1810trr_closed
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 835971437
noncomputable def c1811tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3ccfc0ff0ffc00f0c3c0c3000c3030f0c03f0
noncomputable def c1811tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3043c103070c133073fc3ff3cfcc3f0cfc0ff3ffc
noncomputable def c1811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1811tll c1811tlr
noncomputable def c1811trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302cff4ffdfff4cfdf3f40fd3f07fc1c3f43fd
noncomputable def c1811trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f33f380f3c3ccf0efc3830efc08c0ecc38cce
noncomputable def c1811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1811trl c1811trr
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1811t⟩
theorem c1811tll_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tll.values = true := by
  decide +kernel
theorem c1811tlr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tlr.values = true := by
  decide +kernel
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1811tll c1811tlr (by decide +kernel) c1811tll_closed c1811tlr_closed
theorem c1811trl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811trl.values = true := by
  decide +kernel
theorem c1811trr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811trr.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1811trl c1811trr (by decide +kernel) c1811trl_closed c1811trr_closed
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 835979437
noncomputable def c1812tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c1812tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f04cc1f3043c1fff00c1f3f33fc3ff30c1
noncomputable def c1812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1812tll c1812tlr
noncomputable def c1812trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c08ffdfff4302f3f43fd03f70fd33f73fd
noncomputable def c1812trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfccfce03cf0f33c3bf0e303830ecc38cce
noncomputable def c1812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1812trl c1812trr
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1812t⟩
theorem c1812tll_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tll.values = true := by
  decide +kernel
theorem c1812tlr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tlr.values = true := by
  decide +kernel
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1812tll c1812tlr (by decide +kernel) c1812tll_closed c1812tlr_closed
theorem c1812trl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812trl.values = true := by
  decide +kernel
theorem c1812trr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812trr.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1812trl c1812trr (by decide +kernel) c1812trl_closed c1812trr_closed
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 835995437
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fdf03f400c10c30403c1003c0c03c000c0c030cc0c3c03c
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc00f300fcc33f30c338f0ce03c08300e00c3bf0ce
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 835843457
noncomputable def c1814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330230f040302cc304c0c10c30403c1cc00700f0300f0c030000c30030003c000c1
noncomputable def c1814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc3f3003cc30cecc338c0f300c38300ecc03b3f0203c083f0230038c30e
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1814t⟩
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tl.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tr.values = true := by
  decide +kernel
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 835843477
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13008cc103070c10f0703cc3f00f000c30300fc33fc
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3c0cc0f3c3cf30e3338c0ecc08f020c38fce
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 835843497
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf023c0080302f0f0403c130f0730020c304c03c0030400f0000c0c030c03c330c1
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f300fccc3f3cc0ccc033f00cc00f30c338c30ef0c38300ecfc08ff0200c3b30ce
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 835851537
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff303c03f30fc33c03f000c303003c0ff0
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce3f380f30c08c0e33043c10f3430e
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 835859537
noncomputable def c1818tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc3fc303cc3f0cf000c303003c03f0
noncomputable def c1818tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3400d03343c103070c133073c1
noncomputable def c1818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1818tll c1818tlr
noncomputable def c1818trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38f023038302000b002300b302
noncomputable def c1818trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf0333338fce00cc0f3
noncomputable def c1818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1818trl c1818trr
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1818t⟩
theorem c1818tll_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tll.values = true := by
  decide +kernel
theorem c1818tlr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tlr.values = true := by
  decide +kernel
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1818tll c1818tlr (by decide +kernel) c1818tll_closed c1818tlr_closed
theorem c1818trl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818trl.values = true := by
  decide +kernel
theorem c1818trr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818trr.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1818trl c1818trr (by decide +kernel) c1818trl_closed c1818trr_closed
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 835867537
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcc0f00fcc3f03f03fc00f000c303033c003c
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f333383ce3f38c0e0c383cd33043c10c080ce
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 835891537
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333cc3f0ff00fc33f0c0f00f0c3c033000c3030ccc0cf0
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccce0c38f0e3f383cd0c083c10304cc13f04c0e
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 835907537
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30703cc3f33fc33c03f000c303003c0ff0
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33338fce03ccc0e0f043cd0c0830e
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 835931537
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff303cc3f0cfc33c03f000c303003c0ff0
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc30e3338fce0ff43020304cc10f04c0e
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 835939537
noncomputable def c1823tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c303003c0cf0
noncomputable def c1823tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f307c01c0f30fccff00c1
noncomputable def c1823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1823tll c1823tlr
noncomputable def c1823trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08ffdfff7cfdff07c3d33f43fd
noncomputable def c1823trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfce03cff0ef03830e3c38cce
noncomputable def c1823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1823trl c1823trr
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1823t⟩
theorem c1823tll_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tll.values = true := by
  decide +kernel
theorem c1823tlr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tlr.values = true := by
  decide +kernel
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1823tll c1823tlr (by decide +kernel) c1823tll_closed c1823tlr_closed
theorem c1823trl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823trl.values = true := by
  decide +kernel
theorem c1823trr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823trr.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1823trl c1823trr (by decide +kernel) c1823trl_closed c1823trr_closed
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 835947537
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30703cc3f33fc33c03f000c303003c0ff0
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33338fce03ccc0e0f043fd0c0830e
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 835971537
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30703cc3f33fc33c03f000c303003c0ff0
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33338fce03ccc0e0f043fd0c0830e
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 835979537
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30703cc3f33fc33c03f000c303003c0ff0
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33338fce03ccc0e0f043fd0c0830e
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 835995537
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30703cc3f33fc33c03f000c303003c0ff0
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33338fce03ccc0e0f043fd0c0830e
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 835843557
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c3f33fc03043f000c303003c303c
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfce03cc30e3f043023038cce
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 3395843577
noncomputable def c1829tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30400c1c030430c1c03c0c03c000c0c030003c30001
noncomputable def c1829tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0200c0b030230c083002c0f04c3c13000b3002
noncomputable def c1829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1829tll c1829tlr
noncomputable def c1829trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30e0c038030ec0c3830c233c083f02cfc0b30c2
noncomputable def c1829trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f00fcf03f330fcc00f3cc33b0033300cf00f3
noncomputable def c1829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1829trl c1829trr
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1829t⟩
theorem c1829tll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tll.values = true := by
  decide +kernel
theorem c1829tlr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlr.values = true := by
  decide +kernel
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1829tll c1829tlr (by decide +kernel) c1829tll_closed c1829tlr_closed
theorem c1829trl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trl.values = true := by
  decide +kernel
theorem c1829trr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trr.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1829trl c1829trr (by decide +kernel) c1829trl_closed c1829trr_closed
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 16195843577
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc0803020cc0803c10c30730c130f0400c1300f33001003c00030c00c0c030c03c0c0c1
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300fc03f330fcc00f30c33b30ce303cc030e0c03b300ecc3083f02cfc0830c230038c30e
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 835843597
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc10f04fc133073fc0307cc1c0f03f0cfc00f000c3030c3c30fc
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333cffce03cfcf3f33bf0e333830e303bc0e3c38fce
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 839043217
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f33c08c0ec0ccc020c080c100c3001c307302
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 842243217
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc0333c08c0ec0ccc020c0b0c100c00c1c00b302
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 845443217
noncomputable def c1834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf02303b033300830200c00c1c307302
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1834t⟩
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  decide +kernel
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 851843237
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30380f303040300030302
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 851843257
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0c1000800100c000cc0300c1
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 851843277
noncomputable def c1837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f3303b3023c08033300b0c1000b00c00c000c0304302
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1837t⟩
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  decide +kernel
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 851843297
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300ccf02303b0330c0b0c1300b00c00c000c0307302
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 851843337
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30380f303040300030302
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 851843357
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc00f300c08300e000cc00020c0080001000c0000c003073002
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 851843377
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc0ecc08f0200ccc02000b0020304030003300cc304302
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 851843397
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302300bc020c080c100c000cc0330c1
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303cf033fc08c0e00ccc33
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 851851437
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230380c100c0c3000f00cd
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 851859437
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370c100340cdc0f000100c0c3000f00c1
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3cc08f02c008c020c08c0e
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 851867437
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c0800e30380c100c0c3000f00cd
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 851891437
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e03cc0cd0c08c0e3cc003c00c0c300cc00c1
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 851907437
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230380c100c0c3000f00cd
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 851931437
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e03cfcfd03f4cfd0c08c3cf0f3c3000c0c3000f00c1
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 851939437
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0fd0c08c0ef0040c100c0c3000f0c3d
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 851947437
noncomputable def c1850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230380c100c0c3000f00fd
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1850t⟩
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  decide +kernel
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 851971437
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf03f000c0c3033c0ff0
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfce03ccc0e03f43fd0c08cce
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 851979437
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfce03ccc0e0ff430233383c10cf00c13fc003030c0cf000f00fd
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 851995437
noncomputable def c1853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f380f330383fd0c08cce030403c0cf0cf000c0c303fc00fd
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1853t⟩
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  decide +kernel
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 851843457
noncomputable def c1854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc00e30380c100c003c3004302
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1854t⟩
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  decide +kernel
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 851843477
noncomputable def c1855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccc0ecc08f02c0cf0c1300b03c00c003c0304302
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1855t⟩
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  decide +kernel
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 851843497
noncomputable def c1856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccc3303ccc0e3c0bf02c0cc302300bc02030403000f303cc307302
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1856t⟩
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  decide +kernel
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 851843537
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccce3038f0e3f380c10f0403c00c00f00cf0302
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 851843557
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30380f3030403000f0302
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 2131843577
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e03cc30200c003c03040c2
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 3411843577
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc08002c008c0200040c100c003cc0f30c1
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0f3c3cc00f3038033030b0c2330b033
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 4691843577
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08c020c0b30203070c100c003cc0f0002
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03cf0f3003c033c308cc2303b033
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 5971843577
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023008302cc080c100c003cc0f30c1
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03cf0f3003c033c308cc2303b033
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 8531843577
noncomputable def c1863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e03cc30200c003c03040c2
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1863t⟩
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  decide +kernel
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 9811843577
noncomputable def c1864t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc000f000cc00c20c038c033cc00800020c0080001000c0003c003040302
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1864t⟩
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  decide +kernel
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 11091843577
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b002300830203070c100c003cc0f0002
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0f3c3cc00f3038033030b0c2330b033
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 12371843577
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc080c20c0b3023c0b0c1300b03c00c003c0307c02
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc3303cf0f300cf033330bcc23038c33
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 16211843577
noncomputable def c1867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e30380f3030430200c003c30040c2
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1867t⟩
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  decide +kernel
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 17491843577
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023008302cc080c100c003cc0f30c1
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0f300ff033c308cc230380f3
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 18771843577
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0bc020c0b30203070c100c003cc0f0c02
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0f3c3cc03f303b033c308cc2f308c33
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 21331843577
noncomputable def c1870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3f300fcfce3c38cce03cc0c20f043020cf003003c003c0304c0e
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1870t⟩
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  decide +kernel
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 22611843577
noncomputable def c1871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e03cc30200c003c03040c2
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1871t⟩
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  decide +kernel
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 23891843577
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e03cc30200c003c03040c2
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 25171843577
noncomputable def c1873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e03cc30200c003c03040c2
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1873t⟩
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  decide +kernel
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 851843597
noncomputable def c1874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30380f3030403000f0302
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1874t⟩
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  decide +kernel
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 855051217
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30380f300340300304302
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 855059217
noncomputable def c1876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b00d000b0c100c0001030400d
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1876t⟩
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 855067217
noncomputable def c1877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f3303b3023c08033300b00d000b0c100c00c10034302
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1877t⟩
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  decide +kernel
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 855075217
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300ccf02303b0330c0b00d300b0c100c00c10037302
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 855091217
noncomputable def c1879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30380f300340300304302
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1879t⟩
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  decide +kernel
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 855099217
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00800dc03400230040c100c0001c0070c1
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3003b00e0c0b3023c08c0e
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 855107217
noncomputable def c1881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc0ecc08f0200ccc02000b002003403003070c1c034302
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1881t⟩
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  decide +kernel
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 855115217
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302300bc020c0800d00c00c1c30700d
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303cf033fc08c0e00ccc33
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 855131237
noncomputable def c1883tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7e22000d884003000adbd0001ca728640000d92a1900012a7286406880036217e220001171f8d8000ba801a20001173114000018000000000600d14000018001b60002ea00000003201
noncomputable def c1883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x325430200014e50c0b0fc00178ed000c005e3b4cfc00178ed00000190c09f87ca9ca61019fca72985f878d92a61c3f0002b6f40678d92a61019f2a72985f87f29ca61
noncomputable def c1883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 892279500221) c1883tll c1883tlr
noncomputable def c1883trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19ec9531c9f87b254c72019e01b3128cfc006c946c3f001b2519f87806cc4ac3f14e538f80035394e3e33f14e538f8cfc3254e3e7e1e00014380033254e3ec3f0c9538f8003006c946
noncomputable def c1883trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcfc729c7d3c3f1ca71f4f0fc4a9c7d3000d2a71f4ccfc4a9c7d3000dca71f4c0030d927d333f03649f4ccfc00037b37e1f4e531c80030003793c3f0000decf0fc0d927d3
noncomputable def c1883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27870710898) c1883trl c1883trr
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783070990) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe5392a729ca32541b2401b00018000), (unpackWindows 8 3 5 0xc3f067e1f8880d17e1e033c0030000), c1883t⟩
theorem c1883tll_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tll.values = true := by
  decide +kernel
theorem c1883tlr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlr.values = true := by
  decide +kernel
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 892279500221) c1883tll c1883tlr (by decide +kernel) c1883tll_closed c1883tlr_closed
theorem c1883trl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trl.values = true := by
  decide +kernel
theorem c1883trr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trr.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27870710898) c1883trl c1883trr (by decide +kernel) c1883trl_closed c1883trr_closed
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783070990) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 855131257
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc30403dc0f700100c0c3030300c1
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c0e
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 855131277
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40c100c0c3030330c1
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc08c0e
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 855131297
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f40c100c0c3030330c1
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf023008302cc08c0e
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 855131337
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0fd0c08c0e30300c100c0c30003003d
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 855131357
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303f430230380c100c0c30303003d
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 855131377
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc30403dc0f70013004c0c00c0c3000040c1
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f33038033c0ccf020038302c008c02cc0b00e
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 855131437
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e03cfcfd03f4cfd0c0bc3c0307c3000c0c3030f003d
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 855131457
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0fd0c08c0ef0040c100c0c3030f003d
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 855131477
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40c100c0c3030f30c1
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303ccf02f008302cc0bf02
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 855131497
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b03d03f70fd03070c100c0c3030f003d
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cfc3303cff020c0b3023c08c0e
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 855131537
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc03040fc33f03fc0fc0ff000c0c3033c0c3c
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce3f380f30ff430200f433d03f4c0e
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 855131557
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303f430230380c100c0c3030f003d
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 855139217
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00803dc0f400230040c100c0001c0070c1
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3003b00e0c0b3023c08c0e
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 855147217
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccc0ecc08f02c0cf03d300b0c100c00c100f4302
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 855155217
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccc3303ccc0e3c0bf02c0cc302300bc0200f403003070c1c0f7302
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 855171217
noncomputable def c1899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccce3038f0e3f3803d0cf40c100c00f00f04302
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1899t⟩
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  decide +kernel
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 855179217
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30380f300f40300304302
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 2135187217
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e03cc30200c00c100f40c2
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 855195217
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30380f300f40300304302
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 858243217
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc0e003b00e00cf3023008302000803003070c1c008f02
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 2141443217
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc00f0c080300304c0e
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 3421443217
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0b002300b0c100c00010304002
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f0f3003f0333c08c0e00cc0f3
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 8541443217
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc00f0c080300304c0e
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 9821443217
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc000f0c0380033300cc3002cc00800c1000c00001000080302
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 14941459217
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc33400203070c100c0c30000400d
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0f3c3cc03f30380330c0b3023c0b033
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 14941467217
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302c334c020c0b0c100c0c3003040cd
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0f300ff0330038c0e00cc0f3
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 14941475217
noncomputable def c1910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e03cc0cd00c0c300304302
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1910t⟩
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  decide +kernel
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 14941491217
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf300fc3023038f0e3cc00c100c0c300cc00cd
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 14941499217
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9cec3e430d80030f90c3604ec3e430d80005790302000c00579b40000064302019a0001038066807c839335c000f8b6cd70003e2d0000000c80400000001806b96000060006d8000aa000000af2066766807c839
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2739f2189db0027c86276c139f2189db000c0af1b0c13b007c6c39cec01f1b0ccd700005d70001c86266ecd7000058f000c000da4e766800377204e63e42d8a7398f90b62019a0055dc80030008db7
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566458210) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x15e007c002a3e400018000), (unpackWindows 11 3 5 0x139d813b4e7304e6004ecd719ae9d9a03340030000), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566458210) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 14941507217
noncomputable def c1913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e03cc0cd00c0c300304302
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1913t⟩
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  decide +kernel
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 14941515217
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c3040cd00c0c3003070cd
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0f3c3cc03fccccf33f308c0e0ccff33
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 14941539217
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30230380f30304c3d00c0c30f0040fd
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 14941547217
noncomputable def c1916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e03cc0fd00c0c300304302
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1916t⟩
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  decide +kernel
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 14941555217
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0f30c08c0e00fc0fd33f7c3000c0c300307cfd
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 14941571217
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f043f000c0c3033c0ff0
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3f300fcfce0c08c0e33380f3
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 14941579217
noncomputable def c1919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3f300fcfce3038cce03cc3fd0f040fd3fc003030c0cf00304302
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1919t⟩
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  decide +kernel
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 14941595217
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0fcc03f3f38c0e33380f30ff40c103f4cf000c0c303fc0302
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 16221443217
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c304c0200c0c010307c02
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0f3c3cc03fc0ccc33c038c0e00cfc33
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 21341443217
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc0f33338fce0fcc30230380c100c00f00f04f0e
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 22621443217
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc03f0c080300304c0e
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 867851237
noncomputable def c1924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3cc08f0230fb0c1333700c00c3c300304302
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1924t⟩
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  decide +kernel
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 867851257
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c304ccd000800100c3c30c0300c1
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3e0c0b3023c08033
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 867851277
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc3ecc08f0200ccc0233340020304030f0c300cc304302
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 867851297
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f330fb3023c08033300b0c1333700c00c3c300304302
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 867851337
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03cc0cd3334302003300c00c0c30f0c00c1
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 867851357
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd33370c130040c1033700c0007c3000c0c300033001
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f330f8033c0ccf0200f8302c008c02cc0b03e
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 867851377
noncomputable def c1930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f330fb3023c0b033300b0c1333700c00c3c300304302
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1930t⟩
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  decide +kernel
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 867851397
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023337ccd30080c100c3c30c0330c1
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303ccc3ecc08f02fc0b033
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 867851437
noncomputable def c1932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccc3e03cf30233343023c080cd03070c100f003030c3c30c0f30cd
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1932t⟩
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  decide +kernel
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 867851457
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd30040c1c30403c00c0c30f0c303c
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0f8c3e03ccf023334302cc0803e
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 867851477
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f330fb3023c0b033300b0c1333703c00c3c300304302
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 867851497
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023337ccd30080c100c3c30c0f30c1
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc3303ccc3ecc08f02fc0b033
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 867851537
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0fc303c00c3c3033c3c3c
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f30f3430203043c13334c3e
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 867851557
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03043fcc3f3cfccff303cf0f0cf000c3c303fc00fc
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30cf8cfe3ff8fcd0c08ccd0f04fc10f34c3e
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 867851597
noncomputable def c1938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf330fbc3e03ccccdf33703c00c3c300304302
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1938t⟩
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  decide +kernel
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 867859217
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c034ccd00080c100c3c3000070c1
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3e0c0b3023c08033
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 867867217
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccc3e03cc03ecc08f02c0f8ccd03370cd030403030c3c30c304302
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 2147875217
noncomputable def c1941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf00f3c08c3e03ccccd0c080c100c3c30c307302
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1941t⟩
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  decide +kernel
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 3427875217
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc023334002c0080c100c3c3000070c1
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0f3c3cc033cc08f0230fb033
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 4707875217
noncomputable def c1943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c0f3c3cc0333c08c3ec0cc3020008c02c304030f0c00c13337302
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1943t⟩
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  decide +kernel
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 5987875217
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f03cf0f300ccf0230fb0330c08ccd30080c100c3c30c307302
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 8547875217
noncomputable def c1945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c30230f80f303040cd00c0c30f0c0ccd
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1945t⟩
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  decide +kernel
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 9827875217
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c00b0cdc3040cd33370013007c3000c0c3000040c1
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fc0cc0f3c3cf03e30f8f020c0b30200f8033
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 11107875217
noncomputable def c1947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf00fc0ccf0230f80f30c08ccd30080c100c3c30c307302
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1947t⟩
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  decide +kernel
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 12387875217
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302f334c02f00b0c100c3c300304ccd
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0cc0f3c3cf0333c0bf0230f8c33
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 14947875217
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff0f300fcc3ecc08f0203ccccd03370cd030403030c3c30c304302
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 16227875217
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc334c0100c0c30f0c00c1
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03cf0f300ff03ecc08f0200f8c3e
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 17507875217
noncomputable def c1951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf03fc0ccf0230f80f30c08ccd30080c100c3c30c307302
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1951t⟩
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  decide +kernel
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 18787875217
noncomputable def c1952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302f334c02f00b0c100c3c300304ccd
noncomputable def c1952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0f3c3cf0333c0bf0230f8c33
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1952t⟩
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tl.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tr.values = true := by
  decide +kernel
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 23907875217
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3308c3e03ccccd00c3c300304302
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 25187875217
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cf03ff0f80f333cfccd0c080c100c3c303334c3e
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 867891237
noncomputable def c1955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc0ff0f3c30f033c03f0fcc33303cc3c3000c30300cc00f0
noncomputable def c1955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300c10f330ccf3333ccfc3330c3c33c0c003300c0c300cc
noncomputable def c1955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1955tll c1955tlr
noncomputable def c1955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f34ccdf3373cd0334fc1ff043c13307cc1cf070cd
noncomputable def c1955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cccfe3ffb0f33cf833eccfbf02cc08f0230fbf3e
noncomputable def c1955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1955trl c1955trr
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1955t⟩
theorem c1955tll_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tll.values = true := by
  decide +kernel
theorem c1955tlr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tlr.values = true := by
  decide +kernel
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1955tll c1955tlr (by decide +kernel) c1955tll_closed c1955tlr_closed
theorem c1955trl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955trl.values = true := by
  decide +kernel
theorem c1955trr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955trr.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1955trl c1955trr (by decide +kernel) c1955trl_closed c1955trr_closed
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 867891257
noncomputable def c1956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f80c100c3c300c30ccd
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1956t⟩
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  decide +kernel
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 867891297
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f80c100c3c300c30ccd
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 867891337
noncomputable def c1958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc30c0cf03030cf3c3ff000c3c30fcc000c
noncomputable def c1958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe3f34302ff300c13334c3e
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1958t⟩
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tl.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tr.values = true := by
  decide +kernel
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 867891357
noncomputable def c1959tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1a2cd711ae54000df00f5c7e0000060007ae4400006e3e7ae4401a2c0007ae5400000d71fab988b2ab00f5c43c000000000018001a2b000001808b2ab000001808b2abe235c43c
noncomputable def c1959tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3459546b88d2d000d1d71f3d2d000d100003d2d3459500003d2d345951eb88d2d00000e3f572010000000f5cc1901a2b1eb8f9e801a2b46b8f9e80000000003201000007cf5cc19
noncomputable def c1959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 961572882400) c1959tll c1959tlr
noncomputable def c1959trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x61eb98fc60000646b98fc6000009eb98302000d10000058e345950000058e0000000064302000007eae4302000d1e235cc31000061eb8fd7d0000646b8fd7d000001eb98302
noncomputable def c1959trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1a2cd71f3aeb0000600f5c8e3000067cf5c8e301a2c00003aeb000d1e3e7a67200006000038933459546b8f5ce000d1d71fa5de000d10007a67200006e3f57893
noncomputable def c1959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 920931698013646) c1959trl c1959trr
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 897664273457) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x7cf5ce235c00f5ce3e7ad71fad711a0007ae3f57d71f346b8f1eb8f46b881eb880000300000), (unpackWindows 5 4 5 0x34595000d101a2c0000600000), c1959t⟩
theorem c1959tll_closed : every (GhostNGram.checkLocal c1959M c1959S 3) c1959tll.values = true := by
  decide +kernel
theorem c1959tlr_closed : every (GhostNGram.checkLocal c1959M c1959S 3) c1959tlr.values = true := by
  decide +kernel
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 3) c1959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 961572882400) c1959tll c1959tlr (by decide +kernel) c1959tll_closed c1959tlr_closed
theorem c1959trl_closed : every (GhostNGram.checkLocal c1959M c1959S 3) c1959trl.values = true := by
  decide +kernel
theorem c1959trr_closed : every (GhostNGram.checkLocal c1959M c1959S 3) c1959trr.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 3) c1959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 920931698013646) c1959trl c1959trr (by decide +kernel) c1959trl_closed c1959trr_closed
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 3) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 897664273457) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 867891397
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33023cc0830cdcc334030230c33c30c000c0f03000c3000c1
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cffc33003ccc0f30f0cf3c330c0fb303e030ccfc33
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 867891437
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cf3f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe30f8f3e3ff8fcdff37ccd0304ccd0f34302
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 867891457
noncomputable def c1962tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c1962tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f007f010307cfc0cf0f3cfcf3ffc
noncomputable def c1962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1962tll c1962tlr
noncomputable def c1962trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cd3f37f0d3f07fc1f034ccd
noncomputable def c1962trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f8ffe03ccf3e30fbc3e0cfbf3e
noncomputable def c1962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1962trl c1962trr
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1962t⟩
theorem c1962tll_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tll.values = true := by
  decide +kernel
theorem c1962tlr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tlr.values = true := by
  decide +kernel
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1962tll c1962tlr (by decide +kernel) c1962tll_closed c1962tlr_closed
theorem c1962trl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962trl.values = true := by
  decide +kernel
theorem c1962trr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962trr.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1962trl c1962trr (by decide +kernel) c1962trl_closed c1962trr_closed
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 867891497
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f0f830230f80f33337f3c030433c00c3c303cf3ccd
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 867891537
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3cf0f033c33f3cf00fc3f3000c3c3003c3ff0
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33cf8cfe3ff8fcd0c083c1fff00c13334c3e
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 867891557
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f8ffe03ccc3e3334fcd0c08f3e
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 867891597
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304033c03cf0f3f0000c0f0303c3c0fff0
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc3f3e003cc303e0cf343fcd00c08333e
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 2) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 2) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 2) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 2147899217
noncomputable def c1967tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x63d22914516917018f48a00345a45c063d2283451691703d83c945145145a0f60f2400d1451683d83c90d145145a063d2280003691703d83c900000345a000067c345a70d5800019f45169c3560f495240000003000000000000000c00018f2400000030000019f00369c3560f60f24000345168
noncomputable def c1967tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x18f61145169c3d0063d800345a70f4018f60345169c3d0063d245169180a4018f4800da460290063d20d169180a4000018000369c3d18f60f0d1451689463d83c000345a2518f60f003451689400063c00000da2500000069c35a586400000000da7161918f495000003689463d83d145145a25
noncomputable def c1967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 50177) c1967tll c1967tlr
noncomputable def c1967trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x63d83c34516894618f60f0000da251863d83c00d1689460000060da7167cf800063c00000090e18f4950000002438000019169c59f3e00000070d6961808000019169c35a7d0000000000c4180800063d145a716610063d20000da715400063c345a716610000060da70d69f4000000369c58602
noncomputable def c1967trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x18f61145a44f830063d80036913e0c018f60345a44f8300000600369c3d6c018f49145a70a3700000669c35a3d6c018f4800000d56b0063d200369c28dc00063c0003692720000060000033c4c00063c369c3526a00018f0da460612800063d16918184a00018f45a70d49a8018f48345a70a37
noncomputable def c1967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 449660472637425990) c1967trl c1967trr
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 109676513924681) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 4 6 0x45169c0d169c00369c45145a0d145a00345a69c35a0000da4516910d16910036914514510d14510034510000d145a70d0da70d000003000000), (unpackWindows 7 4 6 0x63d818f4950063d218f60f00018f000006000000), c1967t⟩
theorem c1967tll_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tll.values = true := by
  decide +kernel
theorem c1967tlr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tlr.values = true := by
  decide +kernel
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 50177) c1967tll c1967tlr (by decide +kernel) c1967tll_closed c1967tlr_closed
theorem c1967trl_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trl.values = true := by
  decide +kernel
theorem c1967trr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trr.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 449660472637425990) c1967trl c1967trr (by decide +kernel) c1967trl_closed c1967trr_closed
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 109676513924681) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
