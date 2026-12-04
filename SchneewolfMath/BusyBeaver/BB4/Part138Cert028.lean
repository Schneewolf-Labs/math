import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c2748M : Machine 4 := unpackMachine4 715931577
noncomputable def c2748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f7cfd00c80c100c3c30f0f30c1
noncomputable def c2748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333cccce3ccbf32c03bcce
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2748t⟩
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  decide +kernel
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 715939577
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc3d33f7cfdf0040c100c3c30f0f30c1
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccccef338c33c038c0eccc8f32fccbc0e
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 715947577
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd00cb03203070c100c3c30f0f0cfd
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f338c3333cfc0e3ccbf32c038cce
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 715979577
noncomputable def c2751tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdf9c01f6e768c38003ea50000000c805d46007db9d3f9c01f6e74fb8807d9dc76e201f6771c74800018000000000601874800018001e200016337b8807d9dc
noncomputable def c2751tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7f000072e000e002fd18fe7000038200000190e0bcea000060e76fc3edf0e77bf0fb7c39f3a83edf0c407f0fb7c393efc3edf0e5d460000382
noncomputable def c2751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4184237686437) c2751tll c2751tlr
noncomputable def c2751trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfdbe37e807df6f8dfa3f9ddbe374b7e776f8dd2df9c000e9d8fbf007d74e76fc01f5d39dbd8fb3f46f3b63ecfd18fbd8fb3f46def63ecfd1b7bf007d74e
noncomputable def c2751trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1dbd8fb78e3def63ede38c07d8fb78e3f3b63ede38cfbd8fb78e3a30e000120fce380004833ef7dbe37e9dbdf6f8dfadef7dbe37e80038003893
noncomputable def c2751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4187046776314) c2751trl c2751trr
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33705115462) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xfa3edc0018000), (unpackWindows 17 3 5 0x6f7e76fc7df807f6f7b76f67defced80fbf3a9bf38fe73a8cf38f461c0038000), c2751t⟩
theorem c2751tll_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tll.values = true := by
  decide +kernel
theorem c2751tlr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tlr.values = true := by
  decide +kernel
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4184237686437) c2751tll c2751tlr (by decide +kernel) c2751tll_closed c2751tlr_closed
theorem c2751trl_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751trl.values = true := by
  decide +kernel
theorem c2751trr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751trr.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4187046776314) c2751trl c2751trr (by decide +kernel) c2751trl_closed c2751trr_closed
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33705115462) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 715987577
noncomputable def c2752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3200c8332cccb0c133f7c3c00c3c300307cfd
noncomputable def c2752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33f3bfce30cfcce0f3b0cec0380ce333b3ce
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2752t⟩
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tl.values = true := by
  decide +kernel
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tr.values = true := by
  decide +kernel
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 1999043577
noncomputable def c2753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3c03fccefcc8cce33cc332ccc80c100c3c3cc304f32
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2753t⟩
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  decide +kernel
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 22479043577
noncomputable def c2754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc0f30338cce33cccc10ccbc3c00c0c3c030430e
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2754t⟩
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  decide +kernel
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 23759043577
noncomputable def c2755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3338cf3c0fc33200c3c3c0304cf2
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2755t⟩
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  decide +kernel
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 25039043577
noncomputable def c2756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f3338cf30304030f0f0332
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2756t⟩
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  decide +kernel
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 2005443577
noncomputable def c2757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc030433cfcf3cfcc3c33f000c3030ccc3c3c
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ccf33fccc0f0c38cce3f0433203c8fce
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2757t⟩
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tl.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 3285443577
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3304ccc1fccf000c130304033c0ccf0f03c000c00330fc0f0f33c
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cc330f0c3ccf0f30f3cc0cce0f33830ce0ccc80cf23c338fcce
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 8405443577
noncomputable def c2759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f03c8cce33cff3c0307c3c00c003c0cf0332
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2759t⟩
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  decide +kernel
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 10965443577
noncomputable def c2760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f0038cce33cc0c10cc833c00c3c3cfcf00f2
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2760t⟩
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  decide +kernel
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 16085443577
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc0433c00c003cf0f3f3c
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfccf330fcf0e0cc80f23038cce
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 18645443577
noncomputable def c2762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc100cc8f33cfccf000c1fc0f0033c000c003303c0f0333c
noncomputable def c2762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcf0f30f3ccfcf30f338fcce0c338f0ce0333830f3
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c2762t⟩
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tl.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tr.values = true := by
  decide +kernel
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 21205443577
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc83fcfff00c1fcf00fc00c3c3c0cf3cfc
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccf30fc8cce3f38ff3
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 23765443577
noncomputable def c2764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccce03c80ce33cff3c0307c3c00c03300cf0332
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2764t⟩
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  decide +kernel
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 25045443577
noncomputable def c2765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cfc3ff3ffc0cf3f3c00c0330f0f0cfc
noncomputable def c2765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff330fcf3f3f38cf303c8cce0f383f3
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2765t⟩
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tl.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tr.values = true := by
  decide +kernel
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 728651577
noncomputable def c2766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3333830d0cc8fce0307cfcfff03f000c00f0f0f03c1
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2766t⟩
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  decide +kernel
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 728691577
noncomputable def c2767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33233380c100c3c3cfcf030d
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2767t⟩
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  decide +kernel
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 728715577
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf3f3ffc33c0ff000c0c303cc3c3c
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff300cc33333cccce03343cd0cc8fce
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 728755577
noncomputable def c2769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8cce0304030f0f033d
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2769t⟩
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  decide +kernel
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 728771577
noncomputable def c2770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3333833d0cc8fce0307cfcfff3c3c00c00f0fcf03c1
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2770t⟩
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  decide +kernel
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 731987577
noncomputable def c2771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133f7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c2771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf333383ce00c83320c38fce
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2771t⟩
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tl.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tr.values = true := by
  decide +kernel
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 2015043577
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc30f3f383323338cf30307cfcfff03f000c00f0f0f03c1
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 3295043577
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f3338cf30304030f0f0332
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 8415043577
noncomputable def c2774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce33cc0c100c3c3cfcf0332
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2774t⟩
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  decide +kernel
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 18655043577
noncomputable def c2775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f3338cf30304030f0f0332
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2775t⟩
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  decide +kernel
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 21215043577
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc33f3f383323338cf30307cfcfff3c3c00c00f0fcf03c1
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 22495043577
noncomputable def c2777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce33cc0c100c3c3cfcf0332
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2777t⟩
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  decide +kernel
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 741443577
noncomputable def c2778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33f8cf30304030f0f0332
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2778t⟩
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  decide +kernel
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 744651577
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8cf3fcf833e3cf8cfef034cc1f307c3c00c30300304332
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 744667577
noncomputable def c2780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc0d3337ccd30040c100c3c30f0f30c1
noncomputable def c2780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfcfe30cccf300fb03eccc8f32fcc8cfe
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2780t⟩
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tl.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tr.values = true := by
  decide +kernel
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 744747577
noncomputable def c2781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfcfef0cfc3e0cc8c3e33fbcfdf0f4cfdf004030f0c3c3c0307c32
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2781t⟩
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  decide +kernel
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 744787577
noncomputable def c2782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8cfe0304030f0f3c3d
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2782t⟩
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  decide +kernel
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 747859577
noncomputable def c2783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb00d3337ccd00040c100c3c30f0f30c1
noncomputable def c2783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfcfe30cfc33fccbc3e0ccb3323cc8cfe
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2783t⟩
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tl.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tr.values = true := by
  decide +kernel
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 747867577
noncomputable def c2784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbccd30cbc3203070c100c3c30f0f0ccd
noncomputable def c2784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f3fbc3333cfc3e3ccbf32c0f8cfe
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2784t⟩
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tl.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tr.values = true := by
  decide +kernel
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 747899577
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32d38003b25000148da4740005a3691d00012a52474000529220100011b48804f96807691d01df68da32007780768c801df48da320077800058c00000000601a74800018001df2a523200000003201
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3c6d2793000f4a49e4c0038ed2793cb4e000120c07c80006ae000e002f2f8003800379300014910e08f96800038200000190e08003c6d1b3d000f4a46cf40038ed1b3d000f69529940005a44382
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33435757109) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a36a46c01da54a5a548da43b4a94946d11da34a440018000), (unpackWindows 5 3 5 0xf93e5b969c0038000), c2785t⟩
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785tl.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785tr.values = true := by
  decide +kernel
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33435757109) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 747931577
noncomputable def c2786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cccfe0ccbc3ef3f8cfdf3f7c3c00c3c300307c32
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2786t⟩
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  decide +kernel
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 747939577
noncomputable def c2787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfcfef0cfc3e0cc8c3e33fbcfdf0f4cfdf004030f0c3c3c0307c32
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2787t⟩
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  decide +kernel
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 747947577
noncomputable def c2788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cccfe0ccbc3ef3f8cfdf3f7c3c00c3c300307c32
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2788t⟩
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  decide +kernel
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 747971577
noncomputable def c2789tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc8f03e3c3f7f0fdfc0c8f3fcfcff0f03c000c3f0300cff000c1
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0cc30f30fff8fffeffff8f3fefcffbf0fe0c3f8f0fe0cff80ffe
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2789t⟩
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tl.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 747979577
noncomputable def c2790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff43c133f7cfdf3f3ffc00c3c30f0f00c1
noncomputable def c2790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfffef0cccf333fbcfef0c8332f0f8ffe
noncomputable def c2790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2790tl c2790tr
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2790t⟩
theorem c2790tl_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tl.values = true := by
  decide +kernel
theorem c2790tr_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tr.values = true := by
  decide +kernel
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2790tl c2790tr (by decide +kernel) c2790tl_closed c2790tr_closed
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 747987577
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfffef0cc3fe33fbcfe3ff8332f3f7c320304030f0c3c3c33f7c3e
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 2031043577
noncomputable def c2792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf333f8f3efcfbcfe0cc8cc1f307c3c00c3030030433e
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2792t⟩
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  decide +kernel
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 8431043577
noncomputable def c2793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03f8cfe33cc0c10cc8c3c00c003cf0f00f2
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2793t⟩
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  decide +kernel
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 21231043577
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffc0304332f3f03fc00c3c3c33f0ffc
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcff30ff8ffe33cfc3f
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 23791043577
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f33f8cf30304030f0f0332
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 25071043577
noncomputable def c2796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80c10cc8cfef3f0ffc00c3c3c33f3ffc
noncomputable def c2796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33cc3f33fcccff
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2796t⟩
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tl.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tr.values = true := by
  decide +kernel
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 2037443577
noncomputable def c2797tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333cfcf33f0c0f3c3c03c30f000c3030ccc03f0
noncomputable def c2797tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10f07ffc0304cc10ff33fcc3f0cfcf3f0ffc
noncomputable def c2797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2797tll c2797tlr
noncomputable def c2797trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33fbff20cf8f3ef3c83f2ff0433233c8ff2
noncomputable def c2797trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf33ccff30ff8ffefffbc0f
noncomputable def c2797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2797trl c2797trr
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2797t⟩
theorem c2797tll_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tll.values = true := by
  decide +kernel
theorem c2797tlr_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tlr.values = true := by
  decide +kernel
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2797tll c2797tlr (by decide +kernel) c2797tll_closed c2797tlr_closed
theorem c2797trl_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797trl.values = true := by
  decide +kernel
theorem c2797trr_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797trr.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2797trl c2797trr (by decide +kernel) c2797trl_closed c2797trr_closed
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 8437443577
noncomputable def c2798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc83fcfff00c10cf3f3c00c003cf0f3cfc
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf30fc8cfe3ff8ff3
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2798t⟩
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tl.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 10997443577
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10ff3ffc0307f3c00c00f0f0f3cfc
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333cffe0fc833e33f8cf3
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 14837443577
noncomputable def c2800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff33cccfe3ff8ff30ccbffc0307cfc00c3c3c0ff03f2
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2800t⟩
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  decide +kernel
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 17397443577
noncomputable def c2801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c10cc8ffcfff00c133f3cfc00c03f0f0f03fc
noncomputable def c2801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff0ff8ffef0f8cfef3fbffe
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2801t⟩
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tl.values = true := by
  decide +kernel
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tr.values = true := by
  decide +kernel
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 21237443577
noncomputable def c2802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff33cccfe3ff8ff30ccbffc0307cfc00c3c3c0ff03f2
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2802t⟩
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  decide +kernel
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 23797443577
noncomputable def c2803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc0307cfc00c03f0f0f03fc
noncomputable def c2803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fcffe0fc8cfe0ff8cf3
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2803t⟩
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  decide +kernel
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 25077443577
noncomputable def c2804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c133f3cfc00c03f0f0f03fc
noncomputable def c2804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff333fc3ff3ff8cf30fc8cfe0ff83f3
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2804t⟩
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tl.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tr.values = true := by
  decide +kernel
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 760691577
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcccfe0f343323ffbcfcfff3c3c00c0330fcf00c1
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 760715577
noncomputable def c2806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff33ff833233f83330307cfcfff0ff000c0cf0f0f03cd
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2806t⟩
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  decide +kernel
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 760771577
noncomputable def c2807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcccfe0ff43323ffbffc0307c3c00c03f0f3f03c1
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2807t⟩
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  decide +kernel
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 760795577
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fe0cc8cfe3ff83c1fff00c1f3f0030f0f0cfc3ff03fd
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 2043843577
noncomputable def c2809tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f3c3cccf3f3cc3c33f000c3030ccc303c
noncomputable def c2809tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c833203c8cf2f304fc1fff00c13307fc1
noncomputable def c2809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2809tll c2809tlr
noncomputable def c2809trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8cfef3f83fe3cfbf3e3fcbff20cf80fe
noncomputable def c2809trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f33ccff3303ff0f
noncomputable def c2809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2809trl c2809trr
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2809t⟩
theorem c2809tll_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tll.values = true := by
  decide +kernel
theorem c2809tlr_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tlr.values = true := by
  decide +kernel
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2809tll c2809tlr (by decide +kernel) c2809tll_closed c2809tlr_closed
theorem c2809trl_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809trl.values = true := by
  decide +kernel
theorem c2809trr_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809trr.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2809trl c2809trr (by decide +kernel) c2809trl_closed c2809trr_closed
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 8443843577
noncomputable def c2810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbffc03043320cf3f3c00c003cf0f3cfc
noncomputable def c2810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf333f83fe3ff8ff3
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2810t⟩
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tl.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tr.values = true := by
  decide +kernel
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 11003843577
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf833203c83f2f3f3ffc00c3c3cfcf00c1
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf333f83fe3ff8ff3
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 14843843577
noncomputable def c2812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff33cc3fe3ff8ff30fc80c10ccbcfc00c3c3cfff0cfe
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2812t⟩
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  decide +kernel
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 17403843577
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83320fcbffc00c3c3cf3f00c1
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333ffffef3f83fe3ff8cf3
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 21243843577
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3fcccff3ff8cfe0ff8cf30ccbffc0307cfc00c3c3c0ff03f2
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 23803843577
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff33cc3fe3ff8ff30fc80c10ccbcfc00c3c3cfff0cfe
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 25083843577
noncomputable def c2816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fff00c10ccbcfc00c3c3c33f0ffc
noncomputable def c2816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f30ff8ffe33ccff3
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2816t⟩
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tl.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tr.values = true := by
  decide +kernel
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 2047043577
noncomputable def c2817tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf00fcccf3c3c0cf0f3cc0f33f000f333000c3030c3c0c3c
noncomputable def c2817tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33203c8fc13307cc1ff04ffcfff03fc33f3cfccff00c1
noncomputable def c2817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2817tll c2817tlr
noncomputable def c2817trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffefffbcfe03f8cfe0ff833e3cf8ff2f3c83f2ffcbf3e
noncomputable def c2817trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf033cccf0f3fc0f3c3cff333cc3f3303ff0f
noncomputable def c2817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2817trl c2817trr
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2817t⟩
theorem c2817tll_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tll.values = true := by
  decide +kernel
theorem c2817tlr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tlr.values = true := by
  decide +kernel
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2817tll c2817tlr (by decide +kernel) c2817tll_closed c2817tlr_closed
theorem c2817trl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817trl.values = true := by
  decide +kernel
theorem c2817trr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817trr.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2817trl c2817trr (by decide +kernel) c2817trl_closed c2817trr_closed
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 4607043577
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f33fccffe33f83fe33cc332fff00c1f3f0030f0f0cfc3ff00fe
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 8447043577
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3cffe0cc8cfe33cfcfcfff3c3c00c0330fcf00c1
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 11007043577
noncomputable def c2820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff30f3ccfe3ff8cf3fff00c100c3c3cf3f0332
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2820t⟩
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  decide +kernel
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 14847043577
noncomputable def c2821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fccff33ff8cfe0ff8cf30304ffcfff0cfc00c3c3cf3f0332
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2821t⟩
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  decide +kernel
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 17407043577
noncomputable def c2822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff33f8cf30304030f0f0332
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2822t⟩
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  decide +kernel
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 21247043577
noncomputable def c2823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30ffcffe0cc8cfe33cfffc0307c3c00c03f0f3f03c1
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2823t⟩
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  decide +kernel
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 22527043577
noncomputable def c2824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3ff33f8ffe33cc0c10f07cfc00c3c3cfff0332
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2824t⟩
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  decide +kernel
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 23807043577
noncomputable def c2825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fff00c10ccbcfc00c3c3c33f0ffc
noncomputable def c2825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f30ff8ffe33ccff3
noncomputable def c2825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2825tl c2825tr
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2825t⟩
theorem c2825tl_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tl.values = true := by
  decide +kernel
theorem c2825tr_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tr.values = true := by
  decide +kernel
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2825tl c2825tr (by decide +kernel) c2825tl_closed c2825tr_closed
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 25087043577
noncomputable def c2826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fccff33ff8cfe0ff8cf30304ffcfff0cfc00c3c3cf3f0332
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2826t⟩
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  decide +kernel
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 1986243597
noncomputable def c2827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0cc8cf3f0f0030c0f00c1
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2827t⟩
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  decide +kernel
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 3266251597
noncomputable def c2828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccf33ccbf32f3cf00d0cc80c100c3c3cc307332
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2828t⟩
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  decide +kernel
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 3266291597
noncomputable def c2829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccccfcc340cd0ccbf3c030433000c0c30f0f300d
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2829t⟩
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  decide +kernel
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 3266371597
noncomputable def c2830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1f3f3ffc0304ff000c0cf00fc3c3c
noncomputable def c2830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333c332c3f43fdcff4cf3
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2830t⟩
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tl.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tr.values = true := by
  decide +kernel
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 4549443597
noncomputable def c2831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccf3fccb00ef3cc332ccc80c100c3c3cc304f32
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2831t⟩
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  decide +kernel
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 4584643597
noncomputable def c2832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff3ccccfc0fbf3200f8cf3cccb0c10cc8c0100c3c3c0304f32
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2832t⟩
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  decide +kernel
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 4600643597
noncomputable def c2833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3333f03e0cfb33e0304cc100c3c3cfcf0332
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2833t⟩
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  decide +kernel
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 4607043597
noncomputable def c2834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc0f8cf30304030f0f0332
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2834t⟩
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  decide +kernel
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 5826299597
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf660003a25000128d2474000523491d00011a48804000000320100014948804000469291d01df48d23200778e348c801df28d2320077800058c00000000602cc4800018001df1a4a320fb780038d0
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7d80747e301ec00018bc003800bb3f000f4949e4cf660000483000e000de4c003c69279300014910e08000006438200012910e08003c691a3d01f601c68f4003d251a3d000e38d25b40038e98dda
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33018039345) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x148d251a0e3400e91a4a9294691a4a201c40018000), (unpackWindows 5 3 5 0xfb01ec7b300038000), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33018039345) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 5826307597
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80cdc3340c100c0c30f0f30c1
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333ccf33ccbf3200cfcf3
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 5826379597
noncomputable def c2837tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f0700c100f0703c13c3f3f0fc000c030303c0f000c1
noncomputable def c2837tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cc80f32c3cc8cf32c0cc8c332003f700fd00ccbc332
noncomputable def c2837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246721) c2837tll c2837tlr
noncomputable def c2837trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcf30f30cfcf33f3000cf0033cfcc8ff32ffcc830f3
noncomputable def c2837trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cff033c30cfc003cc00f3033f30cf
noncomputable def c2837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c2837trl c2837trr
noncomputable def c2837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2837tl c2837tr
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2837t⟩
theorem c2837tll_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837tll.values = true := by
  decide +kernel
theorem c2837tlr_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837tlr.values = true := by
  decide +kernel
theorem c2837tl_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246721) c2837tll c2837tlr (by decide +kernel) c2837tll_closed c2837tlr_closed
theorem c2837trl_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837trl.values = true := by
  decide +kernel
theorem c2837trr_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837trr.values = true := by
  decide +kernel
theorem c2837tr_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c2837trl c2837trr (by decide +kernel) c2837trl_closed c2837trr_closed
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2837tl c2837tr (by decide +kernel) c2837tl_closed c2837tr_closed
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 5826387597
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0fd0ccb33203070c100c0c30f0f00fd
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3c03cccfffc80330fcb3f23fc8cf3
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 8386243597
noncomputable def c2839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0f3030433233cc33c3cf0c3c00c0330f0f3f3c
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2839t⟩
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  decide +kernel
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 9666251597
noncomputable def c2840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cc30d0cc8ff30307cfcfff03f000c00f0f0f03c1
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2840t⟩
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  decide +kernel
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 9666259597
noncomputable def c2841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0cc8cf30304030f0f030d
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2841t⟩
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  decide +kernel
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 9666291597
noncomputable def c2842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c33233cc0c100c3c3cfcf030d
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2842t⟩
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  decide +kernel
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 9666299597
noncomputable def c2843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c2843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccf33fccccf0cc8c333334fcd00c8f33
noncomputable def c2843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2843tl c2843tr
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2843t⟩
theorem c2843tl_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tl.values = true := by
  decide +kernel
theorem c2843tr_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tr.values = true := by
  decide +kernel
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2843tl c2843tr (by decide +kernel) c2843tl_closed c2843tr_closed
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 9666315597
noncomputable def c2844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf3f3ffc33c0ff000c0c303cc3c3c
noncomputable def c2844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf33ccff3333c03303343cd0cc8333
noncomputable def c2844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2844tl c2844tr
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2844t⟩
theorem c2844tl_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tl.values = true := by
  decide +kernel
theorem c2844tr_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tr.values = true := by
  decide +kernel
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2844tl c2844tr (by decide +kernel) c2844tl_closed c2844tr_closed
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 9666331597
noncomputable def c2845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0301f3f3f3c33f0ffcffc3cf03fc3f3000c3c3033c3c3c
noncomputable def c2845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3cff33ccccf3333c0320cc83fd0cf4cfd3ff4c33
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2845t⟩
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tl.values = true := by
  decide +kernel
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tr.values = true := by
  decide +kernel
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 9666355597
noncomputable def c2846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0cc8cf30304030f0f033d
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2846t⟩
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  decide +kernel
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 9666371597
noncomputable def c2847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cc33d0cc8ff30307cfcfff3c3c00c00f0fcf03c1
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2847t⟩
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  decide +kernel
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 9666379597
noncomputable def c2848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c33233cc0c100c3c3cfcf033d
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2848t⟩
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  decide +kernel
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 9666387597
noncomputable def c2849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cccf03c8cf3303c03d0cf7f3c00c3c3c0304332
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2849t⟩
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  decide +kernel
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 9666395597
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3010307cfc3cf3f3cfff3ff030f3f3000c3c30f3c3c3c
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf33ccff3333cc333ccc03233f4ffd0cc80f3
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 10949443597
noncomputable def c2851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cc3320c38ff30307cfcfff03f000c00f0f0f03c1
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2851t⟩
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  decide +kernel
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 10952643597
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0c38cf30304030f0f0332
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 10959043597
noncomputable def c2853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c0f333cc0cf030433200c0c3cf0f030e
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2853t⟩
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  decide +kernel
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 10965443597
noncomputable def c2854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30e33cc0c100c3c3cfcf0332
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2854t⟩
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  decide +kernel
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 10984643597
noncomputable def c2855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c33e33cccc100c3c3c0304332
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2855t⟩
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  decide +kernel
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 10991043597
noncomputable def c2856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0cf8cf30304030f0f0332
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2856t⟩
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  decide +kernel
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 10997443597
noncomputable def c2857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cc3320cf8ff30307cfcfff3c3c00c00f0fcf03c1
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2857t⟩
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  decide +kernel
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 11000643597
noncomputable def c2858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c33e33cc0c100c3c3cfcf0332
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2858t⟩
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  decide +kernel
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 11003843597
noncomputable def c2859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cccf0cf8cf3303c33203cbf3c00c3c3c030403e
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2859t⟩
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  decide +kernel
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 11007043597
noncomputable def c2860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccf0cf80f333cff3c0307c3c00c0c3c3cf0332
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2860t⟩
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  decide +kernel
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 12226291597
noncomputable def c2861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333c033033433233cfc3cfcf033000c0c303cc00c1
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2861t⟩
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  decide +kernel
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 12226299597
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc040c1fff3f3cf3f0001ffc3f30f3c3c3000c0c303cc3c3c
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cff33ccccf30c3c33200ccfcd0334ccd00c8c33
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 12226307597
noncomputable def c2863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf0cc803333cff3c0304f3000c0c30f0f00cd
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2863t⟩
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  decide +kernel
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 12226371597
noncomputable def c2864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1fcf3cfcfff03f000c0c303cc3c3c
noncomputable def c2864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333ccf303f433200ccff3
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2864t⟩
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tl.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tr.values = true := by
  decide +kernel
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 12226379597
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307cfcfff3c3c00c0c303cc3f3c
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333ccf303f433200ccff3
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 12226387597
noncomputable def c2866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333c0330cc83f233cff3c0304f3000c0c30f0f00fd
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2866t⟩
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  decide +kernel
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 14786243597
noncomputable def c2867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33cccff0304030f0f0332
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2867t⟩
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  decide +kernel
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 16066291597
noncomputable def c2868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccff0cc80f333cc0c13034c3c00c003cf0f3c0d
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2868t⟩
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  decide +kernel
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 16066299597
noncomputable def c2869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0307ffc000400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c2869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff33ccc333cccff300c8fcdff34ccd3c37f0df334332
noncomputable def c2869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2869tl c2869tr
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2869t⟩
theorem c2869tl_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tl.values = true := by
  decide +kernel
theorem c2869tr_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tr.values = true := by
  decide +kernel
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2869tl c2869tr (by decide +kernel) c2869tl_closed c2869tr_closed
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 16066371597
noncomputable def c2870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc0307c3df3f03fc00c3c3c33f0ffc
noncomputable def c2870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcccff0ffccf33ff7ffd0cc83f3
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2870t⟩
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tl.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tr.values = true := by
  decide +kernel
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 16066379597
noncomputable def c2871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c1f0f7ffc00c3c3cf3f00c1
noncomputable def c2871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fc3320ff4ffdfff4cf3
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2871t⟩
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tl.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tr.values = true := by
  decide +kernel
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 17349443597
noncomputable def c2872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf04cc1f307ffcf3f33fc0307c3ccfc303cc3c0030c0c00f00fc30fc
noncomputable def c2872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffff3f3ccff333fffcefc3bcce0c3bfc10ccbc0e3c38cf3
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2872t⟩
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tl.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tr.values = true := by
  decide +kernel
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 17365443597
noncomputable def c2873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccfff0380f333cc0c10cc8c3c00c003cf0f0c0e
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2873t⟩
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  decide +kernel
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 17384643597
noncomputable def c2874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3e33cccff030433200c3c3cf004c3e
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2874t⟩
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  decide +kernel
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 17397443597
noncomputable def c2875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbffc0304332f3f03fc00c3c3c33f0ffc
noncomputable def c2875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcccff0ffccf3f3f8ffefff83f3
noncomputable def c2875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2875tl c2875tr
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2875t⟩
theorem c2875tl_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tl.values = true := by
  decide +kernel
theorem c2875tr_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tr.values = true := by
  decide +kernel
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2875tl c2875tr (by decide +kernel) c2875tl_closed c2875tr_closed
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 17403843597
noncomputable def c2876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83320fcbffc00c3c3cf3f00c1
noncomputable def c2876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333ffffef3f83fe3ff8cf3
noncomputable def c2876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2876tl c2876tr
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2876t⟩
theorem c2876tl_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tl.values = true := by
  decide +kernel
theorem c2876tr_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tr.values = true := by
  decide +kernel
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2876tl c2876tr (by decide +kernel) c2876tl_closed c2876tr_closed
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 17407043597
noncomputable def c2877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0f8cf30304030f0f0332
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2877t⟩
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  decide +kernel
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 18626291597
noncomputable def c2878tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c2878tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340c1fcf3cfcfff0ccd
noncomputable def c2878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2878tll c2878tlr
noncomputable def c2878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0ff3cfff3f33fcc3f3fcfff333cfc33fccc0f3f3cfc3f
noncomputable def c2878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2878tl c2878tr
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2878t⟩
theorem c2878tll_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tll.values = true := by
  decide +kernel
theorem c2878tlr_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tlr.values = true := by
  decide +kernel
theorem c2878tl_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2878tll c2878tlr (by decide +kernel) c2878tll_closed c2878tlr_closed
theorem c2878tr_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tr.values = true := by
  decide +kernel
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2878tl c2878tr (by decide +kernel) c2878tl_closed c2878tr_closed
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 18626299597
noncomputable def c2879tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c2879tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0d030400d303430d
noncomputable def c2879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c2879tll c2879tlr
noncomputable def c2879trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0ccf33fccc3323f37fcd00c8c33
noncomputable def c2879trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3fcfff3f0fccff
noncomputable def c2879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2879trl c2879trr
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2879t⟩
theorem c2879tll_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tll.values = true := by
  decide +kernel
theorem c2879tlr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tlr.values = true := by
  decide +kernel
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c2879tll c2879tlr (by decide +kernel) c2879tll_closed c2879tlr_closed
theorem c2879trl_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879trl.values = true := by
  decide +kernel
theorem c2879trr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879trr.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2879trl c2879trr (by decide +kernel) c2879trl_closed c2879trr_closed
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 18626371597
noncomputable def c2880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4ffcfff00c133f3cfc00c3c30f0f03fc
noncomputable def c2880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3ff0cccf30fcccff
noncomputable def c2880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2880tl c2880tr
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2880t⟩
theorem c2880tl_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tl.values = true := by
  decide +kernel
theorem c2880tr_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tr.values = true := by
  decide +kernel
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2880tl c2880tr (by decide +kernel) c2880tl_closed c2880tr_closed
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 18626379597
noncomputable def c2881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c133f7cfdf3f3ffc00c3c30f0f00c1
noncomputable def c2881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff33ccff3fff4332f0cfc3f
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2881t⟩
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tl.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tr.values = true := by
  decide +kernel
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 21186243597
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f30f0433233ccff3
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 22466251597
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c3c3c03f3cfc
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f30f3433233ccff3
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 22466259597
noncomputable def c2884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f370cdc0340cd33340c1c307c3c00c3c30000400d
noncomputable def c2884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccf3fcc8c33f3cc332ccc80323f37fcdc0c8f32
noncomputable def c2884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2884tl c2884tr
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2884t⟩
theorem c2884tl_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884tl.values = true := by
  decide +kernel
theorem c2884tr_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884tr.values = true := by
  decide +kernel
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2884tl c2884tr (by decide +kernel) c2884tl_closed c2884tr_closed
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 22466275597
noncomputable def c2885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fccf33fcccff0f340c10f07cfc00c3c3cfff0332
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2885t⟩
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  decide +kernel
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 22466291597
noncomputable def c2886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccf30f343323fcfcfcfff3c3c00c0330fcf00c1
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2886t⟩
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  decide +kernel
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 22466299597
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc040c1f3f3ffc0007ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcf3333ccff300c833233343cd3f34c33
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 22466307597
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc33233ccff3fff00c100c3c3cf3f03cd
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 22466315597
noncomputable def c2889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff33cc3320cccff30307cfcfff0ff000c0cf0f0f03cd
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2889t⟩
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  decide +kernel
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 22466331597
noncomputable def c2890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff33cc3fd0cc8ff30304ffcfff0cfc00c3c3cf3f03c1
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2890t⟩
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  decide +kernel
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 22466355597
noncomputable def c2891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0cc8cf30304030f0f03fd
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2891t⟩
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  decide +kernel
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 22466371597
noncomputable def c2892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccf30ff43323fcfffc0307c3c00c03f0f3f03c1
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2892t⟩
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  decide +kernel
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 22466379597
noncomputable def c2893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0cc8cf33fcc0c10f07cfc00c3c3cfff03fd
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2893t⟩
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  decide +kernel
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 22466387597
noncomputable def c2894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc8cf33fcc0c10ff7cfc00c3c3cfff0332
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2894t⟩
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  decide +kernel
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 22466395597
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f30cc8cf33fcc3c1fff00c1f3f0030f0f0cfc3ff03fd
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 23749443597
noncomputable def c2896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c3c3c03f3cfc
noncomputable def c2896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f30fc83ce33ccff3
noncomputable def c2896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2896tl c2896tr
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2896t⟩
theorem c2896tl_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tl.values = true := by
  decide +kernel
theorem c2896tr_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tr.values = true := by
  decide +kernel
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2896tl c2896tr (by decide +kernel) c2896tl_closed c2896tr_closed
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 23759043597
noncomputable def c2897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0f38cf303fc33200c3c3c03043f2
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2897t⟩
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  decide +kernel
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 23765443597
noncomputable def c2898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccf30cc83ce3fcfcfcfff3c3c00c0330fcf00c1
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2898t⟩
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  decide +kernel
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 23771843597
noncomputable def c2899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3ce33ccff3fff00c100c3c3cf3f0332
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2899t⟩
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  decide +kernel
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 23781443597
noncomputable def c2900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff33cc3f20ff8ff30304ffcfff0cfc00c3c3cf3f0332
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2900t⟩
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  decide +kernel
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 23791043597
noncomputable def c2901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0ff8cf30304030f0f0332
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2901t⟩
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  decide +kernel
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 23797443597
noncomputable def c2902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccf30cc83fe3fcfffc0307c3c00c03f0f3f03c1
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2902t⟩
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  decide +kernel
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 23800643597
noncomputable def c2903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8cf33fcc0c10f07cfc00c3c3cfff0332
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2903t⟩
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  decide +kernel
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 23803843597
noncomputable def c2904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8cf33fcc0c10ccbcfc00c3c3cfff03f2
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2904t⟩
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  decide +kernel
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 23807043597
noncomputable def c2905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f30ff8cf33fcc332fff00c1f3f0030f0f0cfc3ff03f2
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2905t⟩
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  decide +kernel
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 25026243597
noncomputable def c2906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff3fcccf30fcccff0304ffcfff0cfc00c3c3cf3f0332
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2906t⟩
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  decide +kernel
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 773451277
noncomputable def c2907tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33000cc0300ccc3c03f000c303003c33f0
noncomputable def c2907tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c304cc1cf33c010307cc1
noncomputable def c2907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2907tll c2907tlr
noncomputable def c2907trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bf320038c0e0ccb332f337fcd00c8f32
noncomputable def c2907trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff303383cecc38f0efc38c33
noncomputable def c2907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2907trl c2907trr
noncomputable def c2907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2907tl c2907tr
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2907t⟩
theorem c2907tll_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tll.values = true := by
  decide +kernel
theorem c2907tlr_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tlr.values = true := by
  decide +kernel
theorem c2907tl_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2907tll c2907tlr (by decide +kernel) c2907tll_closed c2907tlr_closed
theorem c2907trl_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907trl.values = true := by
  decide +kernel
theorem c2907trr_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907trr.values = true := by
  decide +kernel
theorem c2907tr_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2907trl c2907trr (by decide +kernel) c2907trl_closed c2907trr_closed
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2907tl c2907tr (by decide +kernel) c2907tl_closed c2907tr_closed
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 773451477
noncomputable def c2908tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fccfc303cc3f30f000c303003c03f0
noncomputable def c2908tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dcf04fc1ff07cc103070c133043c1
noncomputable def c2908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c2908tll c2908tlr
noncomputable def c2908trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30efcc8c0ef03b332ff34c320cc8f32
noncomputable def c2908trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccfce3c3bf0e333bc33
noncomputable def c2908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2908trl c2908trr
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2908t⟩
theorem c2908tll_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tll.values = true := by
  decide +kernel
theorem c2908tlr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tlr.values = true := by
  decide +kernel
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c2908tll c2908tlr (by decide +kernel) c2908tll_closed c2908tlr_closed
theorem c2908trl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908trl.values = true := by
  decide +kernel
theorem c2908trr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908trr.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2908trl c2908trr (by decide +kernel) c2908trl_closed c2908trr_closed
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 776651217
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc38cf30c38f32fcc8f0ef034cc1f3040c100c3030c304332
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 2059851217
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc0d0ccb332c304cc100c30300307cc1
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ffc38cf3f3cf30e03cb0f20c38f0e
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 3339851217
noncomputable def c2911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33230cbc0dc0cbc3233040c1c30700100c3030f007cc1
noncomputable def c2911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ccc0ff0cff0e30cccf3cc3bc0e0c3b0f2fcc80f23038f0e
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2911t⟩
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tl.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tr.values = true := by
  decide +kernel
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 4619851217
noncomputable def c2912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32f0370320ccb0c13307c0100c30300307cc1
noncomputable def c2912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ccc0ffc38c3333cc30ecc38c0e03cb0f2f038f0e
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2912t⟩
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tl.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tr.values = true := by
  decide +kernel
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 5899851217
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32ccc8f32c0cbc0d00c833233040c1c304c0100c3030f007cc1
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ccc0f30cff0ec0cccf3cc3bc0e0c3b00ec3c800e3038f0e
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 9739851217
noncomputable def c2914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc800dc037c0dc304cc100c30300307cc1
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303ff0e33cfcf30c3b30efcc80f2c3c8f0e
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2914t⟩
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 11019851217
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc8032c0cb332f3070c13307c0100c30300307c0d
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3303cc333c3bf0e33cfc0e0c3b00ec3c800e303b30e
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 12299851217
noncomputable def c2916tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c13307c0100c303030040c1
noncomputable def c2916tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cbf3203cb33200cb0320cc8f32
noncomputable def c2916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2916tll c2916tlr
noncomputable def c2916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00fc03ccf330cfc33f3cc0333c3bf0e0c3b00e303bc0ecc3b033
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2916t⟩
theorem c2916tll_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tll.values = true := by
  decide +kernel
theorem c2916tlr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tlr.values = true := by
  decide +kernel
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2916tll c2916tlr (by decide +kernel) c2916tll_closed c2916tlr_closed
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  decide +kernel
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 16139851217
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32f0370320ccb0c13307c0100c30300307cc1
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ccc3ffc38c3333cc30ecc38c0e03cb0f2f038f0e
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 17419851217
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbc32f0370320ccb0c13307c0100c30300307cc1
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf330ffc33fc38c3333cc30ecc38c0e03cb0f2f038f0e
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 18699851217
noncomputable def c2919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8332f037032cccb0c13307c0100c30300307cc1
noncomputable def c2919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ccc3f30cfc3333cf30e3c3bc0ec3c8c0e0c3bf0e
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2919t⟩
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tl.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tr.values = true := by
  decide +kernel
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 23819851217
noncomputable def c2920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc8032c0cb332f3070c13307c0100c30300307c0d
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ccc3f30cc0cec338cf33c3830ecc38c0ec3c800ef03bf0e
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2920t⟩
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tl.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 783051217
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c0df034332c304cc100c30300307cc1
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccf0efcc830ecc3bf0e
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 789451277
noncomputable def c2922t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f33c03403320cc3800c1000c3c03003030f0c1
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2922t⟩
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 2) c2922t.values = true := by
  decide +kernel
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 789451297
noncomputable def c2923tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f304f0c10f30400c1f3fc00c0c0c307ccf0f3cc3c0f0f30c00030f00c00c30f0cc3c3f0
noncomputable def c2923tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3cc0f330c3cc3f0e0cc380f0e00ccc03323cc34ff0d3c034f3c10ff04ffc13f034030e
noncomputable def c2923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c2923tl c2923tr
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2923t⟩
theorem c2923tl_closed : every (GhostNGram.checkLocal c2923M c2923S 2) c2923tl.values = true := by
  decide +kernel
theorem c2923tr_closed : every (GhostNGram.checkLocal c2923M c2923S 2) c2923tr.values = true := by
  decide +kernel
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 2) c2923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c2923tl c2923tr (by decide +kernel) c2923tl_closed c2923tr_closed
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 789451397
noncomputable def c2924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304f0c10c007cff0030303c01f33c3cf30f03c3cc30000c3c030f0cc3c3f0
noncomputable def c2924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30f3cc3f0e00038330e000ccf30d3fc34f00d3cf04ffc13f0340332
noncomputable def c2924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c2924tl c2924tr
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2924t⟩
theorem c2924tl_closed : every (GhostNGram.checkLocal c2924M c2924S 2) c2924tl.values = true := by
  decide +kernel
theorem c2924tr_closed : every (GhostNGram.checkLocal c2924M c2924S 2) c2924tr.values = true := by
  decide +kernel
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 2) c2924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c2924tl c2924tr (by decide +kernel) c2924tl_closed c2924tr_closed
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 789451477
noncomputable def c2925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03400c13c307f0c10f0f0fc3c000c3c030030f3fc3c
noncomputable def c2925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cff30e0c3ccf0f3fccc8330e00cc833323ccc8f30e
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2925t⟩
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 2) c2925tl.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 2) c2925tr.values = true := by
  decide +kernel
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 2) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 789451497
noncomputable def c2926t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc03320cc38333300304f0c1000c3c030030f0f00d
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2926t⟩
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 2) c2926t.values = true := by
  decide +kernel
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 789451597
noncomputable def c2927tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3cc3030cc00c30000c0c030f00c0cc30
noncomputable def c2927tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3040c3c00307c3f0f3cc3c0f0f33c3cff0
noncomputable def c2927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53040) c2927tll c2927tlr
noncomputable def c2927trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f034f00d0f034ffc10f304fcc13cf04300d
noncomputable def c2927trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cc00f30c3cc330e3fc34033200c383f0e
noncomputable def c2927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c2927trl c2927trr
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2927t⟩
theorem c2927tll_closed : every (GhostNGram.checkLocal c2927M c2927S 2) c2927tll.values = true := by
  decide +kernel
theorem c2927tlr_closed : every (GhostNGram.checkLocal c2927M c2927S 2) c2927tlr.values = true := by
  decide +kernel
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 2) c2927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53040) c2927tll c2927tlr (by decide +kernel) c2927tll_closed c2927tlr_closed
theorem c2927trl_closed : every (GhostNGram.checkLocal c2927M c2927S 2) c2927trl.values = true := by
  decide +kernel
theorem c2927trr_closed : every (GhostNGram.checkLocal c2927M c2927S 2) c2927trr.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 2) c2927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c2927trl c2927trr (by decide +kernel) c2927trl_closed c2927trr_closed
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 2) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 792651217
noncomputable def c2928tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c103307c3f0f3fc000c103cc3c0f0000c3c03000cc3ccf0
noncomputable def c2928tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cc330e0fc3830f33cc34ff0d3ff04f00d030340332
noncomputable def c2928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c2928tl c2928tr
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2928t⟩
theorem c2928tl_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tl.values = true := by
  decide +kernel
theorem c2928tr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tr.values = true := by
  decide +kernel
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c2928tl c2928tr (by decide +kernel) c2928tl_closed c2928tr_closed
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 795851217
noncomputable def c2929tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc3c0f0f33c3c330000c3c030f30c3cf30
noncomputable def c2929tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf04f0c13f304ff013c004fc013cc0400c1
noncomputable def c2929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c2929tll c2929tlr
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3cc3c330c3cc3f0e0f038330e0c0cc300e00cc8000e3fc34f00d3f034f30d000c80c0e
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2929t⟩
theorem c2929tll_closed : every (GhostNGram.checkLocal c2929M c2929S 2) c2929tll.values = true := by
  decide +kernel
theorem c2929tlr_closed : every (GhostNGram.checkLocal c2929M c2929S 2) c2929tlr.values = true := by
  decide +kernel
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 2) c2929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c2929tll c2929tlr (by decide +kernel) c2929tll_closed c2929tlr_closed
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 2) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 2) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
