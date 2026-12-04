import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c875M : Machine 4 := unpackMachine4 12544789587
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3308fc23c0833d30080c200c4fc003f0cc000000c00f00331
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f0f30fcf333c0ccc333ccf3f3
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 15104789207
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403100f4cc00000c003c00fc0
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff3f300ff3333c080c2c0cf0f3
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 17664789207
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc008c33d0c00800310000030c0cc300033d
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcc03f00cff3cc2cc3080cc20f308c033
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 18944789227
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc033f0c0080cc2300cc03cc000c4000c0000030c000330033d
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 18944789247
noncomputable def c879tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x310c33003ccc0f3300cc0000030c000330c0cc
noncomputable def c879tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c2003f4300200308033d000f7003d300f7033d
noncomputable def c879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c879tll c879tlr
noncomputable def c879trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33033c0f08c0330c0ccccc20c3080cc2c330803c2
noncomputable def c879trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc033fc0cfcc03f0c3cc003fc00fc303f
noncomputable def c879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c879trl c879trr
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c879t⟩
theorem c879tll_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tll.values = true := by
  decide +kernel
theorem c879tlr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tlr.values = true := by
  decide +kernel
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c879tll c879tlr (by decide +kernel) c879tll_closed c879tlr_closed
theorem c879trl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879trl.values = true := by
  decide +kernel
theorem c879trr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879trr.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c879trl c879trr (by decide +kernel) c879trl_closed c879trr_closed
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 18944789287
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0080cc200cf40031c00c7033d00f30c0cc0c33000cc0000030c0c033303cc
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033f003fc303fc00fcc03f00cfcf0330c3cc303333308c033cc0cc003f
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199874) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199874) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 18944789327
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080310cf4c023f000cc000030033003cc
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff3f33fcc03f3ccf0f3c0ccc33cccccf3
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 18944789347
noncomputable def c882tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3100f30c3ccf0f3030cc0000030c0cc30330cc
noncomputable def c882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc008c33df0cf7ff310fcc73f313fcc4033d
noncomputable def c882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c882tll c882tlr
noncomputable def c882trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300ccf3c2fcf0bfcc20f30b3cc23f30833c2
noncomputable def c882trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ffc33f303fc033f0c3cf30f3cc0fcc33f
noncomputable def c882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c882trl c882trr
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fc300), c882t⟩
theorem c882tll_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tll.values = true := by
  decide +kernel
theorem c882tlr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tlr.values = true := by
  decide +kernel
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c882tll c882tlr (by decide +kernel) c882tll_closed c882tlr_closed
theorem c882trl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trl.values = true := by
  decide +kernel
theorem c882trr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882trr.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c882trl c882trr (by decide +kernel) c882trl_closed c882trr_closed
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 18944789387
noncomputable def c883tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3003cc30f30c0cc0000030c0033000ccc
noncomputable def c883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc0cc20f3083002000c4033100cf430c2
noncomputable def c883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c883tll c883tlr
noncomputable def c883trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cf30f30f3cc3f3300ccc333303ccc30f3
noncomputable def c883trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfcc33f03cfcc03fccfcc3ff3cffcc033f
noncomputable def c883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c883trl c883trr
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c883t⟩
theorem c883tll_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tll.values = true := by
  decide +kernel
theorem c883tlr_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tlr.values = true := by
  decide +kernel
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c883tll c883tlr (by decide +kernel) c883tll_closed c883tlr_closed
theorem c883trl_closed : every (GhostNGram.checkLocal c883M c883S 2) c883trl.values = true := by
  decide +kernel
theorem c883trr_closed : every (GhostNGram.checkLocal c883M c883S 2) c883trr.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 2) c883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c883trl c883trr (by decide +kernel) c883trl_closed c883trr_closed
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 2) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 18944789487
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fff03f00cfc30f3300cff0333c0fc3002000c4033dfc3f000000c300f0fc00ff00cc2
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 18944789527
noncomputable def c885tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fc0cff333fc00ff0f0fcfc3f0c3fc0c3f03fc0cff0330c00000030c003f0330fc
noncomputable def c885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc20c0080cc203cf4033d30cf4cf3d000c4fffcffff03ffc03ff0cffccfff00f31
noncomputable def c885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c885tll c885tlr
noncomputable def c885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3c0fff03fcffcf33f30ffcf303fcc3cff0330c3ccc0330cf083fc23c0cc33f3
noncomputable def c885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff33ffcf3fffcfff3fff30ffcf0fffc3fcc0ff03cfccf3fcc3ff33ff
noncomputable def c885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49983) c885trl c885trr
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcfcc3300), c885t⟩
theorem c885tll_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tll.values = true := by
  decide +kernel
theorem c885tlr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tlr.values = true := by
  decide +kernel
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c885tll c885tlr (by decide +kernel) c885tll_closed c885tlr_closed
theorem c885trl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885trl.values = true := by
  decide +kernel
theorem c885trr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885trr.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49983) c885trl c885trr (by decide +kernel) c885trl_closed c885trr_closed
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 18944789587
noncomputable def c886tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff0cffcfc3f003fc30ff030fccc3f330c00000030c003f00f0fc
noncomputable def c886tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff0330cf083fc2300cc0cc20f308c33d03cc4033d0c00b3cc2
noncomputable def c886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c886tll c886tlr
noncomputable def c886trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff30ff00cfcc33f303ff303f3c0fc3ff3cc3cc0ff3cffcff03f
noncomputable def c886trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff33fff3fff0cfff33fffc3fc03ff30ffcf3ff
noncomputable def c886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c886trl c886trr
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 6 3 2 0xfcfcc3300), c886t⟩
theorem c886tll_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tll.values = true := by
  decide +kernel
theorem c886tlr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tlr.values = true := by
  decide +kernel
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c886tll c886tlr (by decide +kernel) c886tll_closed c886tlr_closed
theorem c886trl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886trl.values = true := by
  decide +kernel
theorem c886trr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886trr.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c886trl c886trr (by decide +kernel) c886trl_closed c886trr_closed
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 2) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 21504789207
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2330833d3008f023f0003100000c03300331
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc33fccff0ffcfcc03fc0cf333c3cf03f
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 22813589207
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0833d30080310000cc03f000f1
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff3f300ff3333038f0ec0cf0f3
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 22845589207
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc230f833d3008f0200c40f10000cc03f003f1
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ffcccf0f333f8ffec0cf3f3
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 24064789207
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33fc3cf033cccf3f33c0833d3008fc00000cc000c40c2
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 25344789227
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf020cf4c0200c40cc0f3033100303c03f000c00000300330030c
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ffc0fcff300fc33f33cc0f3c3cf0333308fc2cccf3f3
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 25344789247
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f08cc20f08f020ff4c02030833d00c43313f0000033003c00f300fd
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff03f0cfc0ff3fcc3f3cfcf0f3cccc0f333cc03f
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 25344789287
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0b0330308c023c08cc20cc43cc00c43c00000cc03f0033d
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00ff3f33fcccf303cf0f30fcf03f
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 25344789327
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc23308c020cc433d3c08fc00f30cc000003000f00031
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc33f00ff03fccfccf3cfcc0f3c0cf333c3ccff3
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 25344789347
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f08f020cf4c0203083cc00c43c00000cc03f00331
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff3f33fcf0f3cccc0f333cc03f
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 25344789367
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3308fc23c08c020c080c20cc43cc00c43c00000cc03f0033d
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc33f00ff03fccfc3f3cfcf0f3cccc0f333ccff3
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 25344789387
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3308fc23c0833d30080c200c4fc00f30cc000000c00f00331
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc33f00ff03fccfccf3cfcc0f30ccf333c3ccff3
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 25344789487
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33333f0b0330308c023c08cc20cc43fc00c43c00000cc03f0033d
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfff33ff33fc3fc3ffc0fcff300fc3f3c3cccf3cfcc33f
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 25344789527
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f08f020cf4c0203083fc00c43c00000cc03f00331
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff3f33fcf0f3cccc0f333cc03f
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 25344789567
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30330f08fc20308c023c08cc20cc43fc00c43c00000cc03f0033d
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00ff3f33fcccf303cf0f30fcf03f
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 25344789587
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f08f020cf4c0203083fc00c43c00000cc03f00331
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc33f00ff03fccfc3f3cfcf0f3cccc0f333ccff3
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 2304797267
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xba2e88366abd1000a88366abd12a2e88366abd100000000f0695000000000228100000834e2281451c800002bd1015143c1b353801514000f073445d14000f073400005000078200000000000100a391400000100000003c1a7100a39170000782045d143c1b3538
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xba2e801e0da4fba28e01e0d9a32a2e801e0da4f000a801e0da1f0000001e0d383451c800000a1f2a28e01e0d9a3000a8000003832a28e00007442ba28e00007442015173c1b342a000050000040aa39170000040a000053c1a740a45d173c1b342a722e800000383
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1215819343136477) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0x3c1b3000f001e0d3c1a70000700000), (unpackWindows 13 4 5 0x45d17a39170151745d1401514ba28e2a28eba2e82a2e8451c8000a80000500000), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 3) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 3) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 3) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1215819343136477) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 2304797367
noncomputable def c903tllll : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x19443c0000092616205621800002498585d3623000009160a0142850002458703c050a148c4d4e1c0f0000001399584301400000065611b12060000000583c2408000000000000000200174d85000000008000000004e0f09020000000140000245828
noncomputable def c903tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x815886558c4d744e014651058cd2d89745d5e5d558c4d4e4617541f02458cda12c19443c558c4d744e1dd614800245908cc0005204e65715a3a00000412d5630e0a400050a09162d342400014293538b4d09000001089558c3829014f9755631353918
noncomputable def c903tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 1469704353912) c903tllll c903tlllr
noncomputable def c903tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x5d77584d4e7f7a780001464cd2d563208000005558c4d4e6c175dd602459fde9e00531584d4e7f7a7801480a935399639843158528c4d4e56650c60561399625897477815816334b625d014651139962589747781584e6589625d1dd614a3135395994
noncomputable def c903tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x3e5d664b558c6a8b17975992d5631aa2c5e5d504e65495a8417541f1353995a2240005404b558c6a8b0f9754058cd256a105e5d501633495a84014c60596255632085d7781334b558c82000146596255632085d77816589558c820f975413995256a10
noncomputable def c903tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 1496889205422699016) c903tllrl c903tllrr
noncomputable def c903tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 14268916928908986740) c903tlll c903tllr
noncomputable def c903tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x9160f0540000023135383c150000000f090205004000001846c4814010000008c4d2e0500414f9c9962555ba305d5e726589556e8c014f9c8cd2d55ba303e5d6689558c6a8b179759a255631aa2c5d5e72334b556e8c00000000000081401
noncomputable def c903tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x53e5d33495a77505757974cd2569dd41585d360009163323414651000249974f10519448c4d745d3c4000016255630a46500000565715a312056174d80000088c510000054e2d34190a51174d80000088c510000054b558c291951174d8002458cc8d
noncomputable def c903tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 22371223233577) c903tlrll c903tlrlr
noncomputable def c903tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x445d5e4b556e5d7256175792d55b975c9445d5e8c4d4e655d561757a313539957500053e4b556e5d724f975dd39fdea05615e5d774e7f7a815857975dc59fdea05615d5e5d65495a77504f975dc59fdea05610005314e7f7a815840014fa3135399575
noncomputable def c903tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x3181588c4d745d865de05623135d176195e5d7789558c8b814c6056000249976197781580009265d8657975dd2d56322e0500053189558c8b8140014c52d56322e05445d5e89556e5d72561757a2555b975c93e5d774b558c8b814f975de2556322e05
noncomputable def c903tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 5904537793164745) c903tlrrl c903tlrrr
noncomputable def c903tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 1511368433397783873) c903tlrl c903tlrr
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 5913333894064684) c903tll c903tlr
noncomputable def c903trlll : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x5204e658e3a2a8000015563134f8ba00050a4d4e1c24148651174000024d89a81585d000009362680000015630e0784200000565611b20128000014583c24280a0000050000000a02974d88c000000280a0000054e0f090a0280014282458709052
noncomputable def c903trllr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x5d778165896282588f975dc58cd25616a053181334b628258975de04cd2d8a09620531816589628258975dd60245909e14a0531584d4e5678528001464cd2d8a09120005194d4e2d443480000155631a9b1020005196589628244975dd61353959e14a
noncomputable def c903trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 5739606804074706) c903trlll c903trllr
noncomputable def c903trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x81585d558c4d5e74975de042459fd61ea053e5d658955506e975797596255541ba19445d558c4d5e7497579755631a9199a053e5d334b55506e80014c53995c5616a3e5d774e6549585a97975dd399525616a053e5d558c6a46669757974cd2d5541ba
noncomputable def c903trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x445d360000001409d6174d8000000502700000009160f0900c00000135383c2403000000558c291005d7975413995a211f200050a0000000900d79754058cda211f25d77814d4e7f587a8f9754058cda211f23e5d504e6568847c8d88c280000002403
noncomputable def c903trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 1496889652311581162) c903trlrl c903trlrr
noncomputable def c903trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 27198887798530990442) c903trll c903trlr
noncomputable def c903trrll : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x1e4b558c4d38c00007a25563134e3000005558c8b4031c6511742458cd2cdb81585d0916334b36c142892313538b4730519440009163c2dc001481399584a86f00050a4d4e0f1409c0000193995846c33050a240009162d1cc146512313538f0b7
noncomputable def c903trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x5e5d5016334b7c55cf97541399625f157445d5e89558c724dd61757a255631c9373e5d5016334b7c55d1175792d5631c937585d5e4b558c724dd75dd6135399549277758780009167f42d75dd602458cd492700053e4b558c724dc0014fa255631c937
noncomputable def c903trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 23318343550203) c903trrll c903trrlr
noncomputable def c903trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x5d50840916334968d75421135399525a30519824e65895562cc60609399625558b7781824e65895562c14660858cd2d558b31818216334b5562c651175353996257b3158788c4d4e7f56ddd61e2313539fd5b81585d4d4e65895edde060858cd2d558b
noncomputable def c903trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x7781588c4d4e867fc1480e9353995c63b5d5e5d558c8b6677dde056000245a19ff3181588c4d4e867fc0015b225563135ab0531584d4e655271cf9751a25563135ab5e5d464b558c4d6ac0015b12d563135ab5e5d4689558c4d6ac14f97556322d99df
noncomputable def c903trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 17975301170229491115) c903trrrl c903trrrr
noncomputable def c903trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 27198717240161988951) c903trrl c903trrr
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 5673636098494503) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 1741679499266) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 26 3 8 0x89558c4b558c4e65894d4e7f09167f4e65714d4e654e6561658955334b558c4d4e558c4d16334b4e65491633490916334d4e2d09162d65611b0009164d4e0f09160f4e0f09160f09000009000000), (unpackWindows 27 3 8 0x5d77810531815e5d773e5d77585d5e445d5e5d5e5d81585d19445d053e5d7781583181585d77580531585e5d503e5d5005194400053e585d36445d360005315d362300052000051900050a000005000000), c903t⟩
theorem c903tllll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tllll.values = true := by
  decide +kernel
theorem c903tlllr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlllr.values = true := by
  decide +kernel
theorem c903tlll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 1469704353912) c903tllll c903tlllr (by decide +kernel) c903tllll_closed c903tlllr_closed
theorem c903tllrl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tllrl.values = true := by
  decide +kernel
theorem c903tllrr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tllrr.values = true := by
  decide +kernel
theorem c903tllr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 1496889205422699016) c903tllrl c903tllrr (by decide +kernel) c903tllrl_closed c903tllrr_closed
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 14268916928908986740) c903tlll c903tllr (by decide +kernel) c903tlll_closed c903tllr_closed
theorem c903tlrll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlrll.values = true := by
  decide +kernel
theorem c903tlrlr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlrlr.values = true := by
  decide +kernel
theorem c903tlrl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 22371223233577) c903tlrll c903tlrlr (by decide +kernel) c903tlrll_closed c903tlrlr_closed
theorem c903tlrrl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlrrl.values = true := by
  decide +kernel
theorem c903tlrrr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlrrr.values = true := by
  decide +kernel
theorem c903tlrr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 5904537793164745) c903tlrrl c903tlrrr (by decide +kernel) c903tlrrl_closed c903tlrrr_closed
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 1511368433397783873) c903tlrl c903tlrr (by decide +kernel) c903tlrl_closed c903tlrr_closed
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 5913333894064684) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trlll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trlll.values = true := by
  decide +kernel
theorem c903trllr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trllr.values = true := by
  decide +kernel
theorem c903trll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 5739606804074706) c903trlll c903trllr (by decide +kernel) c903trlll_closed c903trllr_closed
theorem c903trlrl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trlrl.values = true := by
  decide +kernel
theorem c903trlrr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trlrr.values = true := by
  decide +kernel
theorem c903trlr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 1496889652311581162) c903trlrl c903trlrr (by decide +kernel) c903trlrl_closed c903trlrr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 27198887798530990442) c903trll c903trlr (by decide +kernel) c903trll_closed c903trlr_closed
theorem c903trrll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trrll.values = true := by
  decide +kernel
theorem c903trrlr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trrlr.values = true := by
  decide +kernel
theorem c903trrl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 23318343550203) c903trrll c903trrlr (by decide +kernel) c903trrll_closed c903trrlr_closed
theorem c903trrrl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trrrl.values = true := by
  decide +kernel
theorem c903trrrr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trrrr.values = true := by
  decide +kernel
theorem c903trrr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 17975301170229491115) c903trrrl c903trrrr (by decide +kernel) c903trrrl_closed c903trrrr_closed
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 27198717240161988951) c903trrl c903trrr (by decide +kernel) c903trrl_closed c903trrr_closed
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 5673636098494503) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 1741679499266) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 2304797567
noncomputable def c904tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xa58c1d445b648163075116d90529c007513442a03000072142080c0001c85000014000750a1f29f0001d4280000000000801f29c000002000000144470801680c00751344
noncomputable def c904tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1f29f00000a0a000154447282a07ca00009f7181f2801d445f4000500000a0a0000001d4445452a000721f315a08144593df00000000085010000111c21405682000721f31
noncomputable def c904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90848508661628) c904tll c904tlr
noncomputable def c904trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x14a0000070329f2800001c0c014a4593d68229681164f5a0a05a04593d68214a59445b80c968165116e0328207c00072888a5a01d44e03281680751380c8014a1d44e072
noncomputable def c904trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x81680751131bc52a000750c4f5a08001d4313ca5a01d444c6f8207c751164ac529651164c3f81f280000707c014a1d445c1f2a07c751164ad681651164c3f
noncomputable def c904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 491013891) c904trl c904trr
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184851097569826) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x5116401d41d44544470001c0000), (unpackWindows 13 3 6 0x1682081680a5a014a82081f2a07df29f5a058529681f28014a000140000), c904t⟩
theorem c904tll_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tll.values = true := by
  decide +kernel
theorem c904tlr_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tlr.values = true := by
  decide +kernel
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90848508661628) c904tll c904tlr (by decide +kernel) c904tll_closed c904tlr_closed
theorem c904trl_closed : every (GhostNGram.checkLocal c904M c904S 2) c904trl.values = true := by
  decide +kernel
theorem c904trr_closed : every (GhostNGram.checkLocal c904M c904S 2) c904trr.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 491013891) c904trl c904trr (by decide +kernel) c904trl_closed c904trr_closed
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 2) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184851097569826) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 3584797207
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033d03cc7003d00cf433c00000030c000f000031
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf033ccccf33033cc033c3cf430020cf08c0f3
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 2) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 4867997207
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d560132cd9cb2c04aab040560132cd92b2c04aab040003d22281000004c9e56acb012aac165a000255232cb0009918000a00264c0acb00099180000000040000049e9100ab2c00264600000002281
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x56264fb27b5580002c9d9960000b270158000120f2cc800964a658c000120c000264f4832b32002592996a800962a2b2c04ca0f8002800060aab2c0000c0b2cb0000302000b27a582aacc800964a
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758253493465) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1324c9f27a40048000), (unpackWindows 12 3 5 0xcb335664acce596ab2c565996ab32cb55802b00028000), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 2) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758253493465) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
