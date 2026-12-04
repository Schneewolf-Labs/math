import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c3529M : Machine 4 := unpackMachine4 837499337
noncomputable def c3529tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x4d528d34f3481354a3cd3cd204d52800cf3481354a34f34d204d528f3cd3481354a0cd3cd204d528f34d3481354a0cd34d204d528d34d3481354a0000cd200000000000c00744a000003004d52800cd3481354a0cf34d20
noncomputable def c3529tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x744a0cd3483c1d128d34d20f0744a0000c83c00744d3c86ca001d13cf21b281d12800cd20f001d134d21b2800744f3486ca001d100321b284d528d3cf3481354a3cf3cd200074433486ca001d10cf21b28
noncomputable def c3529tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 340067137867040) c3529tlll c3529tllr
noncomputable def c3529tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x45380334d3dc114e034d34f700078000033dc0744a34f3c83c1d128f3cf20f114e000334f701d128f34f20f0744a0cd3c83c1d128d34f20f0744a3cf3483c1d12833cd20f0744a34f3483c1d12800cf20f0744a0cf3c83c
noncomputable def c3529tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x183cf3cf7000780f3cf3dc0001834f3cf700006033cf3dc001e00cf3cf7000780d3cf3dc074580cd3cf701d160d34f3dc114e03cf34f704538033cd3dc114e034f34f700006000cf3dc074583cd3cf70
noncomputable def c3529tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 304428302421872) c3529tlrl c3529tlrr
noncomputable def c3529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127862196881468) c3529tll c3529tlr
noncomputable def c3529trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1cf21b791400000cf3dc610001c321b791514d534f35c2945354f3cd70a400073486de4545354f34d70a514d50cd35c2945354d34d70a401d10000dc2900001b7961004000021b7961d4535400cd70a514d50cf35c29
noncomputable def c3529trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3cf7181e0074400cf28f801d100000a0e00001e5841c0800003cf707020000033dc607874533cd3dc810001cf3cf720474530cd3dc8100000f3cf718400070033dc811d14cd34f7204000000310702
noncomputable def c3529trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1998048189537) c3529trll c3529trlr
noncomputable def c3529trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d121b7935a4535400c829b8745334d7205600744d3dc613874530cd720561d14cf35c815801d13cf3ca3e0001c00dc811801d10cf3ca3e00744d34f28f801d13cd3ca3e00744d3cf28f800073cf72046
noncomputable def c3529trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x74533486d57b1d14cf21b55ec00073cf3d1730001c33cf45cc000734f3d1731d14c321b55ed14d53cf20a6e0001c0003444d14d50cf20a6e45354d34829b914d53cd20a6e45354d3c829b800076de59113
noncomputable def c3529trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 304380252392046) c3529trrl c3529trrr
noncomputable def c3529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1997374999102) c3529trl c3529trr
noncomputable def c3529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50177) c3529tl c3529tr
noncomputable def c3529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 28 3 6 0x21b78f21b3486c321b6de58f3cf34f3c33cf3cd3cd34f0cd3c00cf3cf34d3cd0cf34f34d34d34334d00334f3c834f2033c83cd20d3480cd2000c80000c0000), (unpackWindows 5 3 6 0x114d51d14c01d10001c0000), c3529t⟩
theorem c3529tlll_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529tlll.values = true := by
  decide +kernel
theorem c3529tllr_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529tllr.values = true := by
  decide +kernel
theorem c3529tll_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 340067137867040) c3529tlll c3529tllr (by decide +kernel) c3529tlll_closed c3529tllr_closed
theorem c3529tlrl_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529tlrl.values = true := by
  decide +kernel
theorem c3529tlrr_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529tlrr.values = true := by
  decide +kernel
theorem c3529tlr_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 304428302421872) c3529tlrl c3529tlrr (by decide +kernel) c3529tlrl_closed c3529tlrr_closed
theorem c3529tl_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127862196881468) c3529tll c3529tlr (by decide +kernel) c3529tll_closed c3529tlr_closed
theorem c3529trll_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529trll.values = true := by
  decide +kernel
theorem c3529trlr_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529trlr.values = true := by
  decide +kernel
theorem c3529trl_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1998048189537) c3529trll c3529trlr (by decide +kernel) c3529trll_closed c3529trlr_closed
theorem c3529trrl_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529trrl.values = true := by
  decide +kernel
theorem c3529trrr_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529trrr.values = true := by
  decide +kernel
theorem c3529trr_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 304380252392046) c3529trrl c3529trrr (by decide +kernel) c3529trrl_closed c3529trrr_closed
theorem c3529tr_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1997374999102) c3529trl c3529trr (by decide +kernel) c3529trl_closed c3529trr_closed
theorem c3529t_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50177) c3529tl c3529tr (by decide +kernel) c3529tl_closed c3529tr_closed
noncomputable def c3529 : VerifiedNonhalting4 := ⟨c3529M,
  GhostNGram.check_neverHalts c3529M c3529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3529t_closed)⟩
noncomputable def c3530M : Machine 4 := unpackMachine4 837507337
noncomputable def c3530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3070cccf3300c0fc33f0cc300f03cc3f30f0c0030c0c0c30ccc30f0
noncomputable def c3530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcffce33cff0e0c38f0ef3383323337ccdff07cc10f04fc10337c0e
noncomputable def c3530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c3530tl c3530tr
noncomputable def c3530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3530t⟩
theorem c3530tl_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530tl.values = true := by
  decide +kernel
theorem c3530tr_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530tr.values = true := by
  decide +kernel
theorem c3530t_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c3530tl c3530tr (by decide +kernel) c3530tl_closed c3530tr_closed
noncomputable def c3530 : VerifiedNonhalting4 := ⟨c3530M,
  GhostNGram.check_neverHalts c3530M c3530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3530t_closed)⟩
noncomputable def c3531M : Machine 4 := unpackMachine4 837531337
noncomputable def c3531tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03cc3f3003c3c3000c303030c3330
noncomputable def c3531tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cccc30f0cfc30c0ccfc000cc033c0c
noncomputable def c3531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c3531tll c3531tlr
noncomputable def c3531trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdff040fd33f43c10304cc1f304fc1
noncomputable def c3531trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffce33cff0ef03830e3c3bcce
noncomputable def c3531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3531trl c3531trr
noncomputable def c3531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c3531tl c3531tr
noncomputable def c3531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3531t⟩
theorem c3531tll_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531tll.values = true := by
  decide +kernel
theorem c3531tlr_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531tlr.values = true := by
  decide +kernel
theorem c3531tl_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c3531tll c3531tlr (by decide +kernel) c3531tll_closed c3531tlr_closed
theorem c3531trl_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531trl.values = true := by
  decide +kernel
theorem c3531trr_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531trr.values = true := by
  decide +kernel
theorem c3531tr_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3531trl c3531trr (by decide +kernel) c3531trl_closed c3531trr_closed
theorem c3531t_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c3531tl c3531tr (by decide +kernel) c3531tl_closed c3531tr_closed
noncomputable def c3531 : VerifiedNonhalting4 := ⟨c3531M,
  GhostNGram.check_neverHalts c3531M c3531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3531t_closed)⟩
noncomputable def c3532M : Machine 4 := unpackMachine4 837539337
noncomputable def c3532tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3f3003c30f0f0c333000c303030c0f30
noncomputable def c3532tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1fc040c133073ccc03330cc333c01
noncomputable def c3532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c3532tll c3532tlr
noncomputable def c3532trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3d3f07fc130f4f3d
noncomputable def c3532trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f33bfce33ccf0e303bc0e0c3bf0e
noncomputable def c3532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3532trl c3532trr
noncomputable def c3532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3532tl c3532tr
noncomputable def c3532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3532t⟩
theorem c3532tll_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532tll.values = true := by
  decide +kernel
theorem c3532tlr_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532tlr.values = true := by
  decide +kernel
theorem c3532tl_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c3532tll c3532tlr (by decide +kernel) c3532tll_closed c3532tlr_closed
theorem c3532trl_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532trl.values = true := by
  decide +kernel
theorem c3532trr_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532trr.values = true := by
  decide +kernel
theorem c3532tr_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3532trl c3532trr (by decide +kernel) c3532trl_closed c3532trr_closed
theorem c3532t_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3532tl c3532tr (by decide +kernel) c3532tl_closed c3532tr_closed
noncomputable def c3532 : VerifiedNonhalting4 := ⟨c3532M,
  GhostNGram.check_neverHalts c3532M c3532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3532t_closed)⟩
noncomputable def c3533M : Machine 4 := unpackMachine4 837547337
noncomputable def c3533tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f30fcc3c3000c303030c3330
noncomputable def c3533tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33073cc030730c0fc33f0c0330cc
noncomputable def c3533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12528) c3533tll c3533tlr
noncomputable def c3533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcffce33cff0e0c38f0ef338c0ef3f433203f43c13f07fc133f7c0e
noncomputable def c3533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c3533tl c3533tr
noncomputable def c3533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3533t⟩
theorem c3533tll_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tll.values = true := by
  decide +kernel
theorem c3533tlr_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tlr.values = true := by
  decide +kernel
theorem c3533tl_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12528) c3533tll c3533tlr (by decide +kernel) c3533tll_closed c3533tlr_closed
theorem c3533tr_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tr.values = true := by
  decide +kernel
theorem c3533t_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c3533tl c3533tr (by decide +kernel) c3533tl_closed c3533tr_closed
noncomputable def c3533 : VerifiedNonhalting4 := ⟨c3533M,
  GhostNGram.check_neverHalts c3533M c3533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3533t_closed)⟩
noncomputable def c3534M : Machine 4 := unpackMachine4 837571337
noncomputable def c3534tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f30fcc00f0f0c033000c303030c3330
noncomputable def c3534tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33330c3c33f0c3033c0ccfc000cc03030c
noncomputable def c3534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c3534tll c3534tlr
noncomputable def c3534trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43c13f07fc10304cc1cf30fccff33cc1
noncomputable def c3534trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfcceff38cf30c38f0ef3f4332f03bf0e
noncomputable def c3534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3534trl c3534trr
noncomputable def c3534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3534tl c3534tr
noncomputable def c3534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3534t⟩
theorem c3534tll_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tll.values = true := by
  decide +kernel
theorem c3534tlr_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tlr.values = true := by
  decide +kernel
theorem c3534tl_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c3534tll c3534tlr (by decide +kernel) c3534tll_closed c3534tlr_closed
theorem c3534trl_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534trl.values = true := by
  decide +kernel
theorem c3534trr_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534trr.values = true := by
  decide +kernel
theorem c3534tr_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3534trl c3534trr (by decide +kernel) c3534trl_closed c3534trr_closed
theorem c3534t_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3534tl c3534tr (by decide +kernel) c3534tl_closed c3534tr_closed
noncomputable def c3534 : VerifiedNonhalting4 := ⟨c3534M,
  GhostNGram.check_neverHalts c3534M c3534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3534t_closed)⟩
noncomputable def c3535M : Machine 4 := unpackMachine4 837579337
noncomputable def c3535tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03cc3f3003c3c3000c303030c3330
noncomputable def c3535tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c133070cccfc300ccc333cc
noncomputable def c3535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c3535tll c3535tlr
noncomputable def c3535trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd3f07fc103f7cfd
noncomputable def c3535trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffce33cff0ef03830e3c3bcce
noncomputable def c3535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3535trl c3535trr
noncomputable def c3535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3535tl c3535tr
noncomputable def c3535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3535t⟩
theorem c3535tll_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535tll.values = true := by
  decide +kernel
theorem c3535tlr_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535tlr.values = true := by
  decide +kernel
theorem c3535tl_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c3535tll c3535tlr (by decide +kernel) c3535tll_closed c3535tlr_closed
theorem c3535trl_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535trl.values = true := by
  decide +kernel
theorem c3535trr_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535trr.values = true := by
  decide +kernel
theorem c3535tr_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3535trl c3535trr (by decide +kernel) c3535trl_closed c3535trr_closed
theorem c3535t_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3535tl c3535tr (by decide +kernel) c3535tl_closed c3535tr_closed
noncomputable def c3535 : VerifiedNonhalting4 := ⟨c3535M,
  GhostNGram.check_neverHalts c3535M c3535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3535t_closed)⟩
noncomputable def c3536M : Machine 4 := unpackMachine4 837587337
noncomputable def c3536tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c3ccf0303c3cf303fcc3c0f0f0cc0fc3000cc0f030000c3c030f30c0f330
noncomputable def c3536tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3333c3ccf0333cf0c003300cccf3033cff0f00300ff030fc3c3f033fc3c30c
noncomputable def c3536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c3536tll c3536tlr
noncomputable def c3536trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc8f00e0f3f4ffc10c3f4033203f0433c13cf040cc100304f0c13f3043fc1
noncomputable def c3536trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff30c3ccf3ce3ff383cf33f338ff0e3c3380f0e0cc38f30e0fc3803ce
noncomputable def c3536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c3536trl c3536trr
noncomputable def c3536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249804) c3536tl c3536tr
noncomputable def c3536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3536t⟩
theorem c3536tll_closed : every (GhostNGram.checkLocal c3536M c3536S 2) c3536tll.values = true := by
  decide +kernel
theorem c3536tlr_closed : every (GhostNGram.checkLocal c3536M c3536S 2) c3536tlr.values = true := by
  decide +kernel
theorem c3536tl_closed : every (GhostNGram.checkLocal c3536M c3536S 2) c3536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c3536tll c3536tlr (by decide +kernel) c3536tll_closed c3536tlr_closed
theorem c3536trl_closed : every (GhostNGram.checkLocal c3536M c3536S 2) c3536trl.values = true := by
  decide +kernel
theorem c3536trr_closed : every (GhostNGram.checkLocal c3536M c3536S 2) c3536trr.values = true := by
  decide +kernel
theorem c3536tr_closed : every (GhostNGram.checkLocal c3536M c3536S 2) c3536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c3536trl c3536trr (by decide +kernel) c3536trl_closed c3536trr_closed
theorem c3536t_closed : every (GhostNGram.checkLocal c3536M c3536S 2) c3536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249804) c3536tl c3536tr (by decide +kernel) c3536tl_closed c3536tr_closed
noncomputable def c3536 : VerifiedNonhalting4 := ⟨c3536M,
  GhostNGram.check_neverHalts c3536M c3536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3536t_closed)⟩
noncomputable def c3537M : Machine 4 := unpackMachine4 837443357
noncomputable def c3537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc07c013c073cccc330cc30073f0c3c03f0ccc0030c0c033003c300c
noncomputable def c3537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcffce33cff0e0c38f0ef338c0e0cc800e3f04cc1f3043c1ff07c0e
noncomputable def c3537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3537tl c3537tr
noncomputable def c3537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3537t⟩
theorem c3537tl_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537tl.values = true := by
  decide +kernel
theorem c3537tr_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537tr.values = true := by
  decide +kernel
theorem c3537t_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3537tl c3537tr (by decide +kernel) c3537tl_closed c3537tr_closed
noncomputable def c3537 : VerifiedNonhalting4 := ⟨c3537M,
  GhostNGram.check_neverHalts c3537M c3537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3537t_closed)⟩
noncomputable def c3538M : Machine 4 := unpackMachine4 837443377
noncomputable def c3538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc10f04fc133073cc0307cc1c0303f0cfc00f000c3030c3c30cc
noncomputable def c3538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3f0cfcceff38cf33c3bc0e0c38f32f0c8332fccbf0e
noncomputable def c3538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3538tl c3538tr
noncomputable def c3538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3538t⟩
theorem c3538tl_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538tl.values = true := by
  decide +kernel
theorem c3538tr_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538tr.values = true := by
  decide +kernel
theorem c3538t_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3538tl c3538tr (by decide +kernel) c3538tl_closed c3538tr_closed
noncomputable def c3538 : VerifiedNonhalting4 := ⟨c3538M,
  GhostNGram.check_neverHalts c3538M c3538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3538t_closed)⟩
noncomputable def c3539M : Machine 4 := unpackMachine4 3397443397
noncomputable def c3539tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8fea0000e08000006438249d20000e080000e73c59000e01cf1c6a7480003820000000c80400b00739e0dc5c0000804f56000354c00000000600f56000018001f8000e78007a8003c31
noncomputable def c3539tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7a806adb3000e39ceb8f71f8000a93fd4e000120ebb8800070f000e000ea4c07a807364e000e01e3958f5d80038aa01ea00018380000e78b1eaee20013ee8e938000483
noncomputable def c3539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82281346) c3539tl c3539tr
noncomputable def c3539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 11 3 5 0x1b8fcf5dc7f501eb5dc6a74a4e9fd4e749c0038000), c3539t⟩
theorem c3539tl_closed : every (GhostNGram.checkLocal c3539M c3539S 2) c3539tl.values = true := by
  decide +kernel
theorem c3539tr_closed : every (GhostNGram.checkLocal c3539M c3539S 2) c3539tr.values = true := by
  decide +kernel
theorem c3539t_closed : every (GhostNGram.checkLocal c3539M c3539S 2) c3539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82281346) c3539tl c3539tr (by decide +kernel) c3539tl_closed c3539tr_closed
noncomputable def c3539 : VerifiedNonhalting4 := ⟨c3539M,
  GhostNGram.check_neverHalts c3539M c3539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3539t_closed)⟩
noncomputable def c3540M : Machine 4 := unpackMachine4 8517443397
noncomputable def c3540tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03330c003300c30330f00fc333000c303003c33f0
noncomputable def c3540tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83323f07fc130c8cc1f3073ccfc330cc03043c1
noncomputable def c3540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c3540tll c3540tlr
noncomputable def c3540trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f33bfce00cc30e3c3bff2fccbcf2f03bf0e
noncomputable def c3540trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cc0ff03ff0f3fcfff3fccccf3f3cc00f
noncomputable def c3540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3540trl c3540trr
noncomputable def c3540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3540tl c3540tr
noncomputable def c3540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3540t⟩
theorem c3540tll_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tll.values = true := by
  decide +kernel
theorem c3540tlr_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tlr.values = true := by
  decide +kernel
theorem c3540tl_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c3540tll c3540tlr (by decide +kernel) c3540tll_closed c3540tlr_closed
theorem c3540trl_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540trl.values = true := by
  decide +kernel
theorem c3540trr_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540trr.values = true := by
  decide +kernel
theorem c3540tr_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3540trl c3540trr (by decide +kernel) c3540trl_closed c3540trr_closed
theorem c3540t_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3540tl c3540tr (by decide +kernel) c3540tl_closed c3540tr_closed
noncomputable def c3540 : VerifiedNonhalting4 := ⟨c3540M,
  GhostNGram.check_neverHalts c3540M c3540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3540t_closed)⟩
noncomputable def c3541M : Machine 4 := unpackMachine4 21317443397
noncomputable def c3541tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccc03330c03330f00fc333000c303003c33f0
noncomputable def c3541tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf323f07fc1f0c8cc1f307fcccf30fcc03043c1
noncomputable def c3541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3541tll c3541tlr
noncomputable def c3541trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc333f33bfce30cc30e3c3bff2f3c8ff2f03bf0e
noncomputable def c3541trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc33f3cfff3f3fcfff3fccccf3f3cfc3f
noncomputable def c3541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3541trl c3541trr
noncomputable def c3541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3541tl c3541tr
noncomputable def c3541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3541t⟩
theorem c3541tll_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tll.values = true := by
  decide +kernel
theorem c3541tlr_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tlr.values = true := by
  decide +kernel
theorem c3541tl_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3541tll c3541tlr (by decide +kernel) c3541tll_closed c3541tlr_closed
theorem c3541trl_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541trl.values = true := by
  decide +kernel
theorem c3541trr_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541trr.values = true := by
  decide +kernel
theorem c3541tr_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3541trl c3541trr (by decide +kernel) c3541trl_closed c3541trr_closed
theorem c3541t_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3541tl c3541tr (by decide +kernel) c3541tl_closed c3541tr_closed
noncomputable def c3541 : VerifiedNonhalting4 := ⟨c3541M,
  GhostNGram.check_neverHalts c3541M c3541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3541t_closed)⟩
noncomputable def c3542M : Machine 4 := unpackMachine4 837451437
noncomputable def c3542tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f03f0cfc003cf0c00f000c303030c30f0
noncomputable def c3542tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1cff0ffcc3f0cfcf3f3ffc
noncomputable def c3542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3542tll c3542tlr
noncomputable def c3542trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbccd0ccb33203370cdcf04fc1ff04ccd
noncomputable def c3542trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fc3bcce0c3b30e3c3bfce
noncomputable def c3542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3542trl c3542trr
noncomputable def c3542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3542tl c3542tr
noncomputable def c3542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3542t⟩
theorem c3542tll_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tll.values = true := by
  decide +kernel
theorem c3542tlr_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tlr.values = true := by
  decide +kernel
theorem c3542tl_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3542tll c3542tlr (by decide +kernel) c3542tll_closed c3542tlr_closed
theorem c3542trl_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542trl.values = true := by
  decide +kernel
theorem c3542trr_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542trr.values = true := by
  decide +kernel
theorem c3542tr_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3542trl c3542trr (by decide +kernel) c3542trl_closed c3542trr_closed
theorem c3542t_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3542tl c3542tr (by decide +kernel) c3542tl_closed c3542tr_closed
noncomputable def c3542 : VerifiedNonhalting4 := ⟨c3542M,
  GhostNGram.check_neverHalts c3542M c3542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3542t_closed)⟩
noncomputable def c3543M : Machine 4 := unpackMachine4 837459437
noncomputable def c3543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fc33f0c3ccfc303cf0f00f0c3c0c3000c3030f0c03f0
noncomputable def c3543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1f3043c1cf040c1c307ffccff0ffc0004cc1
noncomputable def c3543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3543tll c3543tlr
noncomputable def c3543trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332cccbccd00cb0cdc0340cd3337032
noncomputable def c3543trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f0cccf3f3cfcceff38f0e0c3b30efc38c33
noncomputable def c3543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3543trl c3543trr
noncomputable def c3543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3543tl c3543tr
noncomputable def c3543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3543t⟩
theorem c3543tll_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543tll.values = true := by
  decide +kernel
theorem c3543tlr_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543tlr.values = true := by
  decide +kernel
theorem c3543tl_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3543tll c3543tlr (by decide +kernel) c3543tll_closed c3543tlr_closed
theorem c3543trl_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543trl.values = true := by
  decide +kernel
theorem c3543trr_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543trr.values = true := by
  decide +kernel
theorem c3543tr_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3543trl c3543trr (by decide +kernel) c3543trl_closed c3543trr_closed
theorem c3543t_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3543tl c3543tr (by decide +kernel) c3543tl_closed c3543tr_closed
noncomputable def c3543 : VerifiedNonhalting4 := ⟨c3543M,
  GhostNGram.check_neverHalts c3543M c3543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3543t_closed)⟩
noncomputable def c3544M : Machine 4 := unpackMachine4 837467437
noncomputable def c3544tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f03f0cfc303cf0c00f000c303030c30f0
noncomputable def c3544tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc13ff3ffc33f3cfccff00c1
noncomputable def c3544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c3544tll c3544tlr
noncomputable def c3544trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b3323ccbf323337ccdff040cdc334332
noncomputable def c3544trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fc3bcce0c3b30e3c3bfce
noncomputable def c3544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3544trl c3544trr
noncomputable def c3544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c3544tl c3544tr
noncomputable def c3544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3544t⟩
theorem c3544tll_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544tll.values = true := by
  decide +kernel
theorem c3544tlr_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544tlr.values = true := by
  decide +kernel
theorem c3544tl_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c3544tll c3544tlr (by decide +kernel) c3544tll_closed c3544tlr_closed
theorem c3544trl_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544trl.values = true := by
  decide +kernel
theorem c3544trr_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544trr.values = true := by
  decide +kernel
theorem c3544tr_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3544trl c3544trr (by decide +kernel) c3544trl_closed c3544trr_closed
theorem c3544t_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c3544tl c3544tr (by decide +kernel) c3544tl_closed c3544tr_closed
noncomputable def c3544 : VerifiedNonhalting4 := ⟨c3544M,
  GhostNGram.check_neverHalts c3544M c3544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3544t_closed)⟩
noncomputable def c3545M : Machine 4 := unpackMachine4 837491437
noncomputable def c3545tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fc33f033c00f0c3c3cf03cc0330ccc0c3000c3030f0c3f30
noncomputable def c3545tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00c1cff0cfcf3f0ffcfcf333c3cf3c3cc0f0c3c0cf30fc
noncomputable def c3545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3545tll c3545tlr
noncomputable def c3545trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f34ccdf3373cd0334fc1ff043c13307cc1cf070cd
noncomputable def c3545trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cfcceff3bcf33c3830ecc3bf32ccc8f32f03bf0e
noncomputable def c3545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3545trl c3545trr
noncomputable def c3545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c3545tl c3545tr
noncomputable def c3545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3545t⟩
theorem c3545tll_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tll.values = true := by
  decide +kernel
theorem c3545tlr_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tlr.values = true := by
  decide +kernel
theorem c3545tl_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3545tll c3545tlr (by decide +kernel) c3545tll_closed c3545tlr_closed
theorem c3545trl_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545trl.values = true := by
  decide +kernel
theorem c3545trr_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545trr.values = true := by
  decide +kernel
theorem c3545tr_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3545trl c3545trr (by decide +kernel) c3545trl_closed c3545trr_closed
theorem c3545t_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c3545tl c3545tr (by decide +kernel) c3545tl_closed c3545tr_closed
noncomputable def c3545 : VerifiedNonhalting4 := ⟨c3545M,
  GhostNGram.check_neverHalts c3545M c3545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3545t_closed)⟩
noncomputable def c3546M : Machine 4 := unpackMachine4 837499437
noncomputable def c3546tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c54c9b12f0f154e6c4bc8a9339ce6c0f1500034bc3c5436312f22a4806c9b08a92364e6c0f1500001800000000060149480001808a9200012322a4b2739b0
noncomputable def c3546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf150d936253c54c9cd89400000032018a92000d894f15006c625002801bdf6000a318f7d801f03631f6007c326c7d801f139b1f6000a4d8f7d8
noncomputable def c3546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33286010840) c3546tll c3546tlr
noncomputable def c3546trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x643820000f7d8e08003806fb61000ec63ed84003cd8fb6101e339b2ca40000defb5101e2000eca40788d8cb2901e2c9b2ca400031efb51
noncomputable def c3546trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38def8db000ec7be36c003b196c46000f365b118003800389301e2c63d4f8078cd8f53e000037da87800031f6a1e01e201bd4f80038076c46
noncomputable def c3546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346473742) c3546trl c3546trr
noncomputable def c3546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036511557157) c3546tl c3546tr
noncomputable def c3546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2739b2731b26c7bc6f7cd8f631e01be736326c1b1801b00018000), (unpackWindows 5 3 5 0xf13c5515240038000), c3546t⟩
theorem c3546tll_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546tll.values = true := by
  decide +kernel
theorem c3546tlr_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546tlr.values = true := by
  decide +kernel
theorem c3546tl_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33286010840) c3546tll c3546tlr (by decide +kernel) c3546tll_closed c3546tlr_closed
theorem c3546trl_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546trl.values = true := by
  decide +kernel
theorem c3546trr_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546trr.values = true := by
  decide +kernel
theorem c3546tr_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346473742) c3546trl c3546trr (by decide +kernel) c3546trl_closed c3546trr_closed
theorem c3546t_closed : every (GhostNGram.checkLocal c3546M c3546S 2) c3546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036511557157) c3546tl c3546tr (by decide +kernel) c3546tl_closed c3546tr_closed
noncomputable def c3546 : VerifiedNonhalting4 := ⟨c3546M,
  GhostNGram.check_neverHalts c3546M c3546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3546t_closed)⟩
noncomputable def c3547M : Machine 4 := unpackMachine4 837507437
noncomputable def c3547tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f03f0cfc303cf0c00f000c303030c30f0
noncomputable def c3547tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070c13307cc13ff3ffc33f3cfccff00c1
noncomputable def c3547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c3547tll c3547tlr
noncomputable def c3547trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c334ccd3f07fc10337ccd
noncomputable def c3547trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fc3bcce0c3b30e3c3bfce
noncomputable def c3547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3547trl c3547trr
noncomputable def c3547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c3547tl c3547tr
noncomputable def c3547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3547t⟩
theorem c3547tll_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547tll.values = true := by
  decide +kernel
theorem c3547tlr_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547tlr.values = true := by
  decide +kernel
theorem c3547tl_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c3547tll c3547tlr (by decide +kernel) c3547tll_closed c3547tlr_closed
theorem c3547trl_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547trl.values = true := by
  decide +kernel
theorem c3547trr_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547trr.values = true := by
  decide +kernel
theorem c3547tr_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3547trl c3547trr (by decide +kernel) c3547trl_closed c3547trr_closed
theorem c3547t_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c3547tl c3547tr (by decide +kernel) c3547tl_closed c3547tr_closed
noncomputable def c3547 : VerifiedNonhalting4 := ⟨c3547M,
  GhostNGram.check_neverHalts c3547M c3547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3547t_closed)⟩
noncomputable def c3548M : Machine 4 := unpackMachine4 837531437
noncomputable def c3548tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f03f0cfc303cf0c00f000c303030c30f0
noncomputable def c3548tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070c13307cc13ff3ffc33f3cfccff00c1
noncomputable def c3548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c3548tll c3548tlr
noncomputable def c3548trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c3f4cfd3f07fc103f7cfd
noncomputable def c3548trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fc3bcce0c3b30e3c3bfce
noncomputable def c3548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3548trl c3548trr
noncomputable def c3548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c3548tl c3548tr
noncomputable def c3548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3548t⟩
theorem c3548tll_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tll.values = true := by
  decide +kernel
theorem c3548tlr_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tlr.values = true := by
  decide +kernel
theorem c3548tl_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c3548tll c3548tlr (by decide +kernel) c3548tll_closed c3548tlr_closed
theorem c3548trl_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548trl.values = true := by
  decide +kernel
theorem c3548trr_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548trr.values = true := by
  decide +kernel
theorem c3548tr_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3548trl c3548trr (by decide +kernel) c3548trl_closed c3548trr_closed
theorem c3548t_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c3548tl c3548tr (by decide +kernel) c3548tl_closed c3548tr_closed
noncomputable def c3548 : VerifiedNonhalting4 := ⟨c3548M,
  GhostNGram.check_neverHalts c3548M c3548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3548t_closed)⟩
noncomputable def c3549M : Machine 4 := unpackMachine4 837539437
noncomputable def c3549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c3549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc1fff3c01f3f33fc3ff00c1
noncomputable def c3549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3549tll c3549tlr
noncomputable def c3549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbcfd0ccb33203f70fdff04c3df0f4cfd
noncomputable def c3549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcffce33cfcf33c3bf0ef03830ecc3bcce
noncomputable def c3549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3549trl c3549trr
noncomputable def c3549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c3549tl c3549tr
noncomputable def c3549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3549t⟩
theorem c3549tll_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tll.values = true := by
  decide +kernel
theorem c3549tlr_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tlr.values = true := by
  decide +kernel
theorem c3549tl_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3549tll c3549tlr (by decide +kernel) c3549tll_closed c3549tlr_closed
theorem c3549trl_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549trl.values = true := by
  decide +kernel
theorem c3549trr_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549trr.values = true := by
  decide +kernel
theorem c3549tr_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3549trl c3549trr (by decide +kernel) c3549trl_closed c3549trr_closed
theorem c3549t_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c3549tl c3549tr (by decide +kernel) c3549tl_closed c3549tr_closed
noncomputable def c3549 : VerifiedNonhalting4 := ⟨c3549M,
  GhostNGram.check_neverHalts c3549M c3549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3549t_closed)⟩
noncomputable def c3550M : Machine 4 := unpackMachine4 837547437
noncomputable def c3550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f03f0cfc303cf0c00f000c303030c30f0
noncomputable def c3550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070c13307cc13ff3ffc33f3cfccff00c1
noncomputable def c3550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c3550tll c3550tlr
noncomputable def c3550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f323038332ccc8f32c3f4cfd3f07fc103f7cfd
noncomputable def c3550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fc3bcce0c3b30e3c3bfce
noncomputable def c3550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3550trl c3550trr
noncomputable def c3550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c3550tl c3550tr
noncomputable def c3550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3550t⟩
theorem c3550tll_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550tll.values = true := by
  decide +kernel
theorem c3550tlr_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550tlr.values = true := by
  decide +kernel
theorem c3550tl_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c3550tll c3550tlr (by decide +kernel) c3550tll_closed c3550tlr_closed
theorem c3550trl_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550trl.values = true := by
  decide +kernel
theorem c3550trr_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550trr.values = true := by
  decide +kernel
theorem c3550tr_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3550trl c3550trr (by decide +kernel) c3550trl_closed c3550trr_closed
theorem c3550t_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c3550tl c3550tr (by decide +kernel) c3550tl_closed c3550tr_closed
noncomputable def c3550 : VerifiedNonhalting4 := ⟨c3550M,
  GhostNGram.check_neverHalts c3550M c3550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3550t_closed)⟩
noncomputable def c3551M : Machine 4 := unpackMachine4 837571437
noncomputable def c3551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3ccfc0ff0ffc00f0c3c0c3000c3030f0c03f0
noncomputable def c3551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3043c103070c133073fc3ff3cfcc3f0cfc0ff3ffc
noncomputable def c3551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3551tll c3551tlr
noncomputable def c3551trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332cff4ffdfff4cfdf3f40fd3f07fc1c3f43fd
noncomputable def c3551trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3ff38cf3f3ccf0efc3830efccbc0ecc3bcce
noncomputable def c3551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3551trl c3551trr
noncomputable def c3551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c3551tl c3551tr
noncomputable def c3551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3551t⟩
theorem c3551tll_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551tll.values = true := by
  decide +kernel
theorem c3551tlr_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551tlr.values = true := by
  decide +kernel
theorem c3551tl_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3551tll c3551tlr (by decide +kernel) c3551tll_closed c3551tlr_closed
theorem c3551trl_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551trl.values = true := by
  decide +kernel
theorem c3551trr_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551trr.values = true := by
  decide +kernel
theorem c3551tr_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3551trl c3551trr (by decide +kernel) c3551trl_closed c3551trr_closed
theorem c3551t_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c3551tl c3551tr (by decide +kernel) c3551tl_closed c3551tr_closed
noncomputable def c3551 : VerifiedNonhalting4 := ⟨c3551M,
  GhostNGram.check_neverHalts c3551M c3551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3551t_closed)⟩
noncomputable def c3552M : Machine 4 := unpackMachine4 837579437
noncomputable def c3552tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c3552tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f04cc1f3043c1fff00c1f3f33fc3ff30c1
noncomputable def c3552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3552tll c3552tlr
noncomputable def c3552trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8ffdfff4332f3f43fd03f70fd33f73fd
noncomputable def c3552trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcffce33cfcf33c3bf0ef03830ecc3bcce
noncomputable def c3552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3552trl c3552trr
noncomputable def c3552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c3552tl c3552tr
noncomputable def c3552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3552t⟩
theorem c3552tll_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tll.values = true := by
  decide +kernel
theorem c3552tlr_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tlr.values = true := by
  decide +kernel
theorem c3552tl_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3552tll c3552tlr (by decide +kernel) c3552tll_closed c3552tlr_closed
theorem c3552trl_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552trl.values = true := by
  decide +kernel
theorem c3552trr_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552trr.values = true := by
  decide +kernel
theorem c3552tr_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3552trl c3552trr (by decide +kernel) c3552trl_closed c3552trr_closed
theorem c3552t_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c3552tl c3552tr (by decide +kernel) c3552tl_closed c3552tr_closed
noncomputable def c3552 : VerifiedNonhalting4 := ⟨c3552M,
  GhostNGram.check_neverHalts c3552M c3552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3552t_closed)⟩
noncomputable def c3553M : Machine 4 := unpackMachine4 837587437
noncomputable def c3553tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x53aa000da9400000032019a92000da9407d00038e0739c000ead0f3500034c4002c01c63826a70003ab453aa0001231cea800048c3cd40000600000000018052520000601d5480001809a9200012314e70003ab4
noncomputable def c3553tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x38e319e3739c01b5d5800380039939a9c01b5d580798071546000e01e35394e7006d756000038e2c78000463838201e600014380038071c6901e6000f0a40000e31c5900000190e08f35006d726
noncomputable def c3553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1987093477029) c3553tl c3553tr
noncomputable def c3553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x1ceaa9d501e6e7394e74d4e3cd535240038000), c3553t⟩
theorem c3553tl_closed : every (GhostNGram.checkLocal c3553M c3553S 2) c3553tl.values = true := by
  decide +kernel
theorem c3553tr_closed : every (GhostNGram.checkLocal c3553M c3553S 2) c3553tr.values = true := by
  decide +kernel
theorem c3553t_closed : every (GhostNGram.checkLocal c3553M c3553S 2) c3553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1987093477029) c3553tl c3553tr (by decide +kernel) c3553tl_closed c3553tr_closed
noncomputable def c3553 : VerifiedNonhalting4 := ⟨c3553M,
  GhostNGram.check_neverHalts c3553M c3553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3553t_closed)⟩
noncomputable def c3554M : Machine 4 := unpackMachine4 837451457
noncomputable def c3554tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fccfc303cc3f30f000c303003c03f0
noncomputable def c3554tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dcf04fc1ff07cc103070c133043c1
noncomputable def c3554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c3554tll c3554tlr
noncomputable def c3554trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e003b00ef038f323f34332cccbf32
noncomputable def c3554trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcffce3c3bf0ef338cf3
noncomputable def c3554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c3554trl c3554trr
noncomputable def c3554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3554tl c3554tr
noncomputable def c3554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3554t⟩
theorem c3554tll_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tll.values = true := by
  decide +kernel
theorem c3554tlr_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tlr.values = true := by
  decide +kernel
theorem c3554tl_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c3554tll c3554tlr (by decide +kernel) c3554tll_closed c3554tlr_closed
theorem c3554trl_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554trl.values = true := by
  decide +kernel
theorem c3554trr_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554trr.values = true := by
  decide +kernel
theorem c3554tr_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c3554trl c3554trr (by decide +kernel) c3554trl_closed c3554trr_closed
theorem c3554t_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3554tl c3554tr (by decide +kernel) c3554tl_closed c3554tr_closed
noncomputable def c3554 : VerifiedNonhalting4 := ⟨c3554M,
  GhostNGram.check_neverHalts c3554M c3554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3554t_closed)⟩
noncomputable def c3555M : Machine 4 := unpackMachine4 837459457
noncomputable def c3555tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc010304001c3f33fcc0043f0cfc00f000c3030c3c303c
noncomputable def c3555tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccdc034c0d0334fc1ff043c13307cc1cf0400d
noncomputable def c3555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c3555tll c3555tlr
noncomputable def c3555trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00eccc8f32fcc8c32f0c8032cf34fcdc0c8332
noncomputable def c3555trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f0cccf3f3cfcceff38f0e0c3b30efc38c33
noncomputable def c3555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3555trl c3555trr
noncomputable def c3555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3555tl c3555tr
noncomputable def c3555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3555t⟩
theorem c3555tll_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tll.values = true := by
  decide +kernel
theorem c3555tlr_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tlr.values = true := by
  decide +kernel
theorem c3555tl_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c3555tll c3555tlr (by decide +kernel) c3555tll_closed c3555tlr_closed
theorem c3555trl_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555trl.values = true := by
  decide +kernel
theorem c3555trr_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555trr.values = true := by
  decide +kernel
theorem c3555tr_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3555trl c3555trr (by decide +kernel) c3555trl_closed c3555trr_closed
theorem c3555t_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3555tl c3555tr (by decide +kernel) c3555tl_closed c3555tr_closed
noncomputable def c3555 : VerifiedNonhalting4 := ⟨c3555M,
  GhostNGram.check_neverHalts c3555M c3555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3555t_closed)⟩
noncomputable def c3556M : Machine 4 := unpackMachine4 837467457
noncomputable def c3556tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff003cc0f00fcc3c03f000c303003c33f0
noncomputable def c3556tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d33373c13f07fc13307cc130040c1c3043c1
noncomputable def c3556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c3556tll c3556tlr
noncomputable def c3556trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3800ec03bc0eccc8f32c0cbc320ccbf32
noncomputable def c3556trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3cf3bfcefc3b0cef338c33
noncomputable def c3556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3556trl c3556trr
noncomputable def c3556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3556tl c3556tr
noncomputable def c3556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3556t⟩
theorem c3556tll_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tll.values = true := by
  decide +kernel
theorem c3556tlr_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tlr.values = true := by
  decide +kernel
theorem c3556tl_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c3556tll c3556tlr (by decide +kernel) c3556tll_closed c3556tlr_closed
theorem c3556trl_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556trl.values = true := by
  decide +kernel
theorem c3556trr_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556trr.values = true := by
  decide +kernel
theorem c3556tr_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3556trl c3556trr (by decide +kernel) c3556trl_closed c3556trr_closed
theorem c3556t_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3556tl c3556tr (by decide +kernel) c3556tl_closed c3556tr_closed
noncomputable def c3556 : VerifiedNonhalting4 := ⟨c3556M,
  GhostNGram.check_neverHalts c3556M c3556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3556t_closed)⟩
noncomputable def c3557M : Machine 4 := unpackMachine4 837475457
noncomputable def c3557tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38071b6149d20000e0a6e5800060d01e6000ece40000e31b5101f0000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c3557tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003993000e38c676ce938000483624e000120dcb60000483000038da878079807174600000190e08000463638201e60001c380038076c4e
noncomputable def c3557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1564576056194) c3557tl c3557tr
noncomputable def c3557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e72d9372d6c4a4e9624e749c0038000), c3557t⟩
theorem c3557tl_closed : every (GhostNGram.checkLocal c3557M c3557S 2) c3557tl.values = true := by
  decide +kernel
theorem c3557tr_closed : every (GhostNGram.checkLocal c3557M c3557S 2) c3557tr.values = true := by
  decide +kernel
theorem c3557t_closed : every (GhostNGram.checkLocal c3557M c3557S 2) c3557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1564576056194) c3557tl c3557tr (by decide +kernel) c3557tl_closed c3557tr_closed
noncomputable def c3557 : VerifiedNonhalting4 := ⟨c3557M,
  GhostNGram.check_neverHalts c3557M c3557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3557t_closed)⟩
noncomputable def c3558M : Machine 4 := unpackMachine4 837491457
noncomputable def c3558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033cc3c03f000c303003c33f0
noncomputable def c3558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1f3043c1cf070c1cff0c010304cc1
noncomputable def c3558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c3558tll c3558tlr
noncomputable def c3558trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bf32003b00e0ccb3323034ccd3f34f32
noncomputable def c3558trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfccecc38f0efc3bfce
noncomputable def c3558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3558trl c3558trr
noncomputable def c3558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c3558tl c3558tr
noncomputable def c3558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3558t⟩
theorem c3558tll_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tll.values = true := by
  decide +kernel
theorem c3558tlr_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tlr.values = true := by
  decide +kernel
theorem c3558tl_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c3558tll c3558tlr (by decide +kernel) c3558tll_closed c3558tlr_closed
theorem c3558trl_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558trl.values = true := by
  decide +kernel
theorem c3558trr_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558trr.values = true := by
  decide +kernel
theorem c3558tr_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3558trl c3558trr (by decide +kernel) c3558trl_closed c3558trr_closed
theorem c3558t_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c3558tl c3558tr (by decide +kernel) c3558tl_closed c3558tr_closed
noncomputable def c3558 : VerifiedNonhalting4 := ⟨c3558M,
  GhostNGram.check_neverHalts c3558M c3558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3558t_closed)⟩
noncomputable def c3559M : Machine 4 := unpackMachine4 837499457
noncomputable def c3559tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c0c0f0f3cc3c330c3cc000f0f30c30c30330c0c030000c30030f00c30330
noncomputable def c3559tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00f3cc3c33fc00ff0c3fc3cff030fc003f0c0fc0ccf0033c30cf0f33c3c3f0
noncomputable def c3559tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246000) c3559tlll c3559tllr
noncomputable def c3559tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0400c1ff0073c013f00733013c007cffccc007ccfcf3cf3c0fcf0ff3f001
noncomputable def c3559tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c13cf07c3c1ff30403c10cf07ccc1cf304f0c10c30730c1fc304fcc1
noncomputable def c3559tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c3559tlrl c3559tlrr
noncomputable def c3559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c3559tll c3559tlr
noncomputable def c3559trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c373f0df0c37cc0dcf037330df0034ffc1fff043fc103f07cfc1cff07300d
noncomputable def c3559trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00efc03bc00e3fccbff320c038f332fcccb3fcdcf33733cd00cc80f32
noncomputable def c3559trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c3559trll c3559trlr
noncomputable def c3559trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33bf0ce3fc3bcf0e0fc3bff0efcc38330e3cc38030e3f03bfc0ef0c380f0e
noncomputable def c3559trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3fffcc33f30f3cffcf3fcfcfffce0c3cff3ceff338f3ce3ff3bf0f3
noncomputable def c3559trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c3559trrl c3559trrr
noncomputable def c3559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248846) c3559trl c3559trr
noncomputable def c3559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259009) c3559tl c3559tr
noncomputable def c3559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0x3f3c3f00), c3559t⟩
theorem c3559tlll_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tlll.values = true := by
  decide +kernel
theorem c3559tllr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tllr.values = true := by
  decide +kernel
theorem c3559tll_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246000) c3559tlll c3559tllr (by decide +kernel) c3559tlll_closed c3559tllr_closed
theorem c3559tlrl_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tlrl.values = true := by
  decide +kernel
theorem c3559tlrr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tlrr.values = true := by
  decide +kernel
theorem c3559tlr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c3559tlrl c3559tlrr (by decide +kernel) c3559tlrl_closed c3559tlrr_closed
theorem c3559tl_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c3559tll c3559tlr (by decide +kernel) c3559tll_closed c3559tlr_closed
theorem c3559trll_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559trll.values = true := by
  decide +kernel
theorem c3559trlr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559trlr.values = true := by
  decide +kernel
theorem c3559trl_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c3559trll c3559trlr (by decide +kernel) c3559trll_closed c3559trlr_closed
theorem c3559trrl_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559trrl.values = true := by
  decide +kernel
theorem c3559trrr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559trrr.values = true := by
  decide +kernel
theorem c3559trr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c3559trrl c3559trrr (by decide +kernel) c3559trrl_closed c3559trrr_closed
theorem c3559tr_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248846) c3559trl c3559trr (by decide +kernel) c3559trl_closed c3559trr_closed
theorem c3559t_closed : every (GhostNGram.checkLocal c3559M c3559S 2) c3559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259009) c3559tl c3559tr (by decide +kernel) c3559tl_closed c3559tr_closed
noncomputable def c3559 : VerifiedNonhalting4 := ⟨c3559M,
  GhostNGram.check_neverHalts c3559M c3559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3559t_closed)⟩
noncomputable def c3560M : Machine 4 := unpackMachine4 837507457
noncomputable def c3560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fccfc303cc3f30f000c303003c03f0
noncomputable def c3560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dcf04fc1ff07cc103070c133043c1
noncomputable def c3560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c3560tll c3560tlr
noncomputable def c3560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e003b00ef038f323f34332cccbf32
noncomputable def c3560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcffce3c3bf0ef338cf3
noncomputable def c3560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c3560trl c3560trr
noncomputable def c3560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3560tl c3560tr
noncomputable def c3560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3560t⟩
theorem c3560tll_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560tll.values = true := by
  decide +kernel
theorem c3560tlr_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560tlr.values = true := by
  decide +kernel
theorem c3560tl_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c3560tll c3560tlr (by decide +kernel) c3560tll_closed c3560tlr_closed
theorem c3560trl_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560trl.values = true := by
  decide +kernel
theorem c3560trr_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560trr.values = true := by
  decide +kernel
theorem c3560tr_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c3560trl c3560trr (by decide +kernel) c3560trl_closed c3560trr_closed
theorem c3560t_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3560tl c3560tr (by decide +kernel) c3560tl_closed c3560tr_closed
noncomputable def c3560 : VerifiedNonhalting4 := ⟨c3560M,
  GhostNGram.check_neverHalts c3560M c3560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3560t_closed)⟩
noncomputable def c3561M : Machine 4 := unpackMachine4 837531457
noncomputable def c3561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f33f0c0f3c3c03c30f000c3030f0c03f0
noncomputable def c3561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff07cc10f073c103070c1fff0c01f004cc1
noncomputable def c3561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c3561tll c3561tlr
noncomputable def c3561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b3323ccbf323ff7ffdf0f4cfdf3f4332
noncomputable def c3561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcffce33cfcf33c3bf0ef03830ecc3bcce
noncomputable def c3561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3561trl c3561trr
noncomputable def c3561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3561tl c3561tr
noncomputable def c3561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3561t⟩
theorem c3561tll_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tll.values = true := by
  decide +kernel
theorem c3561tlr_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tlr.values = true := by
  decide +kernel
theorem c3561tl_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c3561tll c3561tlr (by decide +kernel) c3561tll_closed c3561tlr_closed
theorem c3561trl_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561trl.values = true := by
  decide +kernel
theorem c3561trr_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561trr.values = true := by
  decide +kernel
theorem c3561tr_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3561trl c3561trr (by decide +kernel) c3561trl_closed c3561trr_closed
theorem c3561t_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3561tl c3561tr (by decide +kernel) c3561tl_closed c3561tr_closed
noncomputable def c3561 : VerifiedNonhalting4 := ⟨c3561M,
  GhostNGram.check_neverHalts c3561M c3561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3561t_closed)⟩
noncomputable def c3562M : Machine 4 := unpackMachine4 837539457
noncomputable def c3562tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300703cc3f33fcc3c03f000c303003c33f0
noncomputable def c3562tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4fc1ff04c3df3043c103070c133073c1
noncomputable def c3562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c3562tll c3562tlr
noncomputable def c3562trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bf32003b00e0ccb332f3f4ffdfff4f32
noncomputable def c3562trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fc3bcce0c3b30e3c3bfce
noncomputable def c3562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3562trl c3562trr
noncomputable def c3562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3562tl c3562tr
noncomputable def c3562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3562t⟩
theorem c3562tll_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562tll.values = true := by
  decide +kernel
theorem c3562tlr_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562tlr.values = true := by
  decide +kernel
theorem c3562tl_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c3562tll c3562tlr (by decide +kernel) c3562tll_closed c3562tlr_closed
theorem c3562trl_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562trl.values = true := by
  decide +kernel
theorem c3562trr_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562trr.values = true := by
  decide +kernel
theorem c3562tr_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3562trl c3562trr (by decide +kernel) c3562trl_closed c3562trr_closed
theorem c3562t_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3562tl c3562tr (by decide +kernel) c3562tl_closed c3562tr_closed
noncomputable def c3562 : VerifiedNonhalting4 := ⟨c3562M,
  GhostNGram.check_neverHalts c3562M c3562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3562t_closed)⟩
noncomputable def c3563M : Machine 4 := unpackMachine4 837547457
noncomputable def c3563tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300703cc3f33fcc3c03f000c303003c33f0
noncomputable def c3563tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3f07fc130f43c1c304cc1f3073c1
noncomputable def c3563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3563tll c3563tlr
noncomputable def c3563trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e003b00ef038f32f0c8332cccbf32
noncomputable def c3563trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcffce3c3bf0ef33bc33
noncomputable def c3563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c3563trl c3563trr
noncomputable def c3563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3563tl c3563tr
noncomputable def c3563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3563t⟩
theorem c3563tll_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tll.values = true := by
  decide +kernel
theorem c3563tlr_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tlr.values = true := by
  decide +kernel
theorem c3563tl_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3563tll c3563tlr (by decide +kernel) c3563tll_closed c3563tlr_closed
theorem c3563trl_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563trl.values = true := by
  decide +kernel
theorem c3563trr_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563trr.values = true := by
  decide +kernel
theorem c3563tr_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c3563trl c3563trr (by decide +kernel) c3563trl_closed c3563trr_closed
theorem c3563t_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3563tl c3563tr (by decide +kernel) c3563tl_closed c3563tr_closed
noncomputable def c3563 : VerifiedNonhalting4 := ⟨c3563M,
  GhostNGram.check_neverHalts c3563M c3563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3563t_closed)⟩
noncomputable def c3564M : Machine 4 := unpackMachine4 837555457
noncomputable def c3564tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38071b6149d20000e0a6e5800068d01e6000ece40000e31b5101f0000e36000a00718d800000000600f3700001803cdc000d7100000003201
noncomputable def c3564tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003993000e38c676ce9380004836a4e000120dcb68000483000038da878079807174600000190e08000463638201e60001c380038076c4e
noncomputable def c3564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1568871023490) c3564tl c3564tr
noncomputable def c3564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e72db372d6d4a4e96a4e749c0038000), c3564t⟩
theorem c3564tl_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564tl.values = true := by
  decide +kernel
theorem c3564tr_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564tr.values = true := by
  decide +kernel
theorem c3564t_closed : every (GhostNGram.checkLocal c3564M c3564S 2) c3564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1568871023490) c3564tl c3564tr (by decide +kernel) c3564tl_closed c3564tr_closed
noncomputable def c3564 : VerifiedNonhalting4 := ⟨c3564M,
  GhostNGram.check_neverHalts c3564M c3564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3564t_closed)⟩
noncomputable def c3565M : Machine 4 := unpackMachine4 837571457
noncomputable def c3565tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303c03f30fcc3c03f000c303003c33f0
noncomputable def c3565tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f04cc130040c1c307cc1
noncomputable def c3565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c3565tll c3565tlr
noncomputable def c3565trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0efcc800ec03b33233f4ffd0cc8f32
noncomputable def c3565trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfccecc38f0efc3bfce
noncomputable def c3565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3565trl c3565trr
noncomputable def c3565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3565tl c3565tr
noncomputable def c3565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3565t⟩
theorem c3565tll_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tll.values = true := by
  decide +kernel
theorem c3565tlr_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tlr.values = true := by
  decide +kernel
theorem c3565tl_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c3565tll c3565tlr (by decide +kernel) c3565tll_closed c3565tlr_closed
theorem c3565trl_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565trl.values = true := by
  decide +kernel
theorem c3565trr_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565trr.values = true := by
  decide +kernel
theorem c3565tr_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3565trl c3565trr (by decide +kernel) c3565trl_closed c3565trr_closed
theorem c3565t_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3565tl c3565tr (by decide +kernel) c3565tl_closed c3565tr_closed
noncomputable def c3565 : VerifiedNonhalting4 := ⟨c3565M,
  GhostNGram.check_neverHalts c3565M c3565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3565t_closed)⟩
noncomputable def c3566M : Machine 4 := unpackMachine4 837579457
noncomputable def c3566tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300703cc3f33fcc3c03f000c303003c33f0
noncomputable def c3566tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f7fc130f40fd0f073c1c304cc1f304fc1
noncomputable def c3566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3566tll c3566tlr
noncomputable def c3566trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bf32003b00e0ccb3320ff73fd3ff4f32
noncomputable def c3566trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfccecc38f0efc3bfce
noncomputable def c3566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3566trl c3566trr
noncomputable def c3566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3566tl c3566tr
noncomputable def c3566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3566t⟩
theorem c3566tll_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tll.values = true := by
  decide +kernel
theorem c3566tlr_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tlr.values = true := by
  decide +kernel
theorem c3566tl_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3566tll c3566tlr (by decide +kernel) c3566tll_closed c3566tlr_closed
theorem c3566trl_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566trl.values = true := by
  decide +kernel
theorem c3566trr_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566trr.values = true := by
  decide +kernel
theorem c3566tr_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3566trl c3566trr (by decide +kernel) c3566trl_closed c3566trr_closed
theorem c3566t_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3566tl c3566tr (by decide +kernel) c3566tl_closed c3566tr_closed
noncomputable def c3566 : VerifiedNonhalting4 := ⟨c3566M,
  GhostNGram.check_neverHalts c3566M c3566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3566t_closed)⟩
noncomputable def c3567M : Machine 4 := unpackMachine4 837587457
noncomputable def c3567tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff003cc0f00fcc3c03f000c303003c33f0
noncomputable def c3567tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73c13f07fc13307cc130040c1c3043c1
noncomputable def c3567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c3567tll c3567tlr
noncomputable def c3567trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c3b00ef03830e3ccbf323ff4332ccc800e
noncomputable def c3567trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff30f3b3ce033b0cef33bfce
noncomputable def c3567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c3567trl c3567trr
noncomputable def c3567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3567tl c3567tr
noncomputable def c3567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3567t⟩
theorem c3567tll_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tll.values = true := by
  decide +kernel
theorem c3567tlr_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tlr.values = true := by
  decide +kernel
theorem c3567tl_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c3567tll c3567tlr (by decide +kernel) c3567tll_closed c3567tlr_closed
theorem c3567trl_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567trl.values = true := by
  decide +kernel
theorem c3567trr_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567trr.values = true := by
  decide +kernel
theorem c3567tr_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c3567trl c3567trr (by decide +kernel) c3567trl_closed c3567trr_closed
theorem c3567t_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3567tl c3567tr (by decide +kernel) c3567tl_closed c3567tr_closed
noncomputable def c3567 : VerifiedNonhalting4 := ⟨c3567M,
  GhostNGram.check_neverHalts c3567M c3567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3567t_closed)⟩
noncomputable def c3568M : Machine 4 := unpackMachine4 837443477
noncomputable def c3568tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fccfc303cc3f30f000c303003c03f0
noncomputable def c3568tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323f07fc130c83c1c304cc1f3073c1
noncomputable def c3568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3568tll c3568tlr
noncomputable def c3568trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e0c3b30e3c38c0eccc8f32fccbc0e
noncomputable def c3568trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcfc33f338fceff38cf3
noncomputable def c3568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3568trl c3568trr
noncomputable def c3568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3568tl c3568tr
noncomputable def c3568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3568t⟩
theorem c3568tll_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568tll.values = true := by
  decide +kernel
theorem c3568tlr_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568tlr.values = true := by
  decide +kernel
theorem c3568tl_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3568tll c3568tlr (by decide +kernel) c3568tll_closed c3568tlr_closed
theorem c3568trl_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568trl.values = true := by
  decide +kernel
theorem c3568trr_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568trr.values = true := by
  decide +kernel
theorem c3568tr_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3568trl c3568trr (by decide +kernel) c3568trl_closed c3568trr_closed
theorem c3568t_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3568tl c3568tr (by decide +kernel) c3568tl_closed c3568tr_closed
noncomputable def c3568 : VerifiedNonhalting4 := ⟨c3568M,
  GhostNGram.check_neverHalts c3568M c3568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3568t_closed)⟩
noncomputable def c3569M : Machine 4 := unpackMachine4 3397443497
noncomputable def c3569tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x267480003825ee60000e080038071b6101e6000ecc40000e31b5149d20000e0800a00718d862dc0000804f3600035c400000000600f36000018001f0000e3600000003201
noncomputable def c3569tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000e64c0038e319dbdcce000120e6c5800070f62f6000264c0798071646000e01db1380000e36a1e000118d8e08079800060e9b1600136e8e938000483
noncomputable def c3569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3569tl c3569tr
noncomputable def c3569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xc5ed7b980f33cd9362e674a4e9dcce749c0038000), c3569t⟩
theorem c3569tl_closed : every (GhostNGram.checkLocal c3569M c3569S 2) c3569tl.values = true := by
  decide +kernel
theorem c3569tr_closed : every (GhostNGram.checkLocal c3569M c3569S 2) c3569tr.values = true := by
  decide +kernel
theorem c3569t_closed : every (GhostNGram.checkLocal c3569M c3569S 2) c3569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3569tl c3569tr (by decide +kernel) c3569tl_closed c3569tr_closed
noncomputable def c3569 : VerifiedNonhalting4 := ⟨c3569M,
  GhostNGram.check_neverHalts c3569M c3569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3569t_closed)⟩
noncomputable def c3570M : Machine 4 := unpackMachine4 16197443497
noncomputable def c3570tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb00739e062de000080775600035cc01f8000e782ac800139e03d58000173375600005cc00000000600f56000018062fc0002640f5600035cc
noncomputable def c3570tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x139e0e09274800038262d20000e080000064382000039cf1640038073c7101ea000f0c4f560273c41dd5809cf106ac58013c79
noncomputable def c3570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c3570tll c3570tlr
noncomputable def c3570trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2bba807364e000e01e395807a801364eaeea004d93807a807364e01eb39e36cabbace78db2000039e2c78f56027882edd5809e20baac58004f3e
noncomputable def c3570trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdd7639ceb8f75d8273ae3000e39ceb8cf5d8e73ae3000e000ea4c0038273ae35a4e000120eac58000483ab160001e3cf5d8273ae3
noncomputable def c3570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1001666905219) c3570trl c3570trr
noncomputable def c3570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883344910) c3570tl c3570tr
noncomputable def c3570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 13 3 5 0x6ebb3d775dd407aeeac3d59562d8b4a4e95a4e749c0038000), c3570t⟩
theorem c3570tll_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570tll.values = true := by
  decide +kernel
theorem c3570tlr_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570tlr.values = true := by
  decide +kernel
theorem c3570tl_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c3570tll c3570tlr (by decide +kernel) c3570tll_closed c3570tlr_closed
theorem c3570trl_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570trl.values = true := by
  decide +kernel
theorem c3570trr_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570trr.values = true := by
  decide +kernel
theorem c3570tr_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1001666905219) c3570trl c3570trr (by decide +kernel) c3570trl_closed c3570trr_closed
theorem c3570t_closed : every (GhostNGram.checkLocal c3570M c3570S 2) c3570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883344910) c3570tl c3570tr (by decide +kernel) c3570tl_closed c3570tr_closed
noncomputable def c3570 : VerifiedNonhalting4 := ⟨c3570M,
  GhostNGram.check_neverHalts c3570M c3570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3570t_closed)⟩
noncomputable def c3571M : Machine 4 := unpackMachine4 837451537
noncomputable def c3571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3043fccff00fcffc303cc3f33f0f3c03f0c3c0030c0c00f033c0ff0
noncomputable def c3571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcffce33cff0e0c38f0ef3383323f37fcdff07cc10f04fc10f37c0e
noncomputable def c3571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c3571tl c3571tr
noncomputable def c3571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3571t⟩
theorem c3571tl_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571tl.values = true := by
  decide +kernel
theorem c3571tr_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571tr.values = true := by
  decide +kernel
theorem c3571t_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c3571tl c3571tr (by decide +kernel) c3571tl_closed c3571tr_closed
noncomputable def c3571 : VerifiedNonhalting4 := ⟨c3571M,
  GhostNGram.check_neverHalts c3571M c3571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3571t_closed)⟩
noncomputable def c3572M : Machine 4 := unpackMachine4 837459537
noncomputable def c3572tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f30fccfc0ff0ffc0cf0f3c00f000c3030c3c03f0
noncomputable def c3572tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd03373c13f07fc13307cc100040c1c3043c1
noncomputable def c3572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c3572tll c3572tlr
noncomputable def c3572trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbc0e0ccb3323cc8032c0c8fcd0f373cdff37c32
noncomputable def c3572trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3f33bfcecc38f0efc38c33
noncomputable def c3572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3572trl c3572trr
noncomputable def c3572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3572tl c3572tr
noncomputable def c3572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3572t⟩
theorem c3572tll_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572tll.values = true := by
  decide +kernel
theorem c3572tlr_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572tlr.values = true := by
  decide +kernel
theorem c3572tl_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c3572tll c3572tlr (by decide +kernel) c3572tll_closed c3572tlr_closed
theorem c3572trl_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572trl.values = true := by
  decide +kernel
theorem c3572trr_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572trr.values = true := by
  decide +kernel
theorem c3572tr_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3572trl c3572trr (by decide +kernel) c3572trl_closed c3572trr_closed
theorem c3572t_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3572tl c3572tr (by decide +kernel) c3572tl_closed c3572tr_closed
noncomputable def c3572 : VerifiedNonhalting4 := ⟨c3572M,
  GhostNGram.check_neverHalts c3572M c3572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3572t_closed)⟩
noncomputable def c3573M : Machine 4 := unpackMachine4 837467537
noncomputable def c3573tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f03f0cfc0ff0c3c0cf000c303003c3cf0
noncomputable def c3573tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f04cc1f3043c1cff00c103f30fc0ff30c1
noncomputable def c3573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c3573tll c3573tlr
noncomputable def c3573trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc38f32fccbc0eff343320f373cd3f37332
noncomputable def c3573trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcffce33cfcf3f3383cefc380cec33b3ce
noncomputable def c3573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3573trl c3573trr
noncomputable def c3573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c3573tl c3573tr
noncomputable def c3573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3573t⟩
theorem c3573tll_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tll.values = true := by
  decide +kernel
theorem c3573tlr_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tlr.values = true := by
  decide +kernel
theorem c3573tl_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c3573tll c3573tlr (by decide +kernel) c3573tll_closed c3573tlr_closed
theorem c3573trl_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573trl.values = true := by
  decide +kernel
theorem c3573trr_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573trr.values = true := by
  decide +kernel
theorem c3573tr_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3573trl c3573trr (by decide +kernel) c3573trl_closed c3573trr_closed
theorem c3573t_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c3573tl c3573tr (by decide +kernel) c3573tl_closed c3573tr_closed
noncomputable def c3573 : VerifiedNonhalting4 := ⟨c3573M,
  GhostNGram.check_neverHalts c3573M c3573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3573t_closed)⟩
noncomputable def c3574M : Machine 4 := unpackMachine4 837491537
noncomputable def c3574tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0cf0f3c03f0ccc00f000c30300cc30f0
noncomputable def c3574tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f00fcc3f0cfcccf0f3cffc303c0cf3f3c
noncomputable def c3574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c3574tll c3574tlr
noncomputable def c3574trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf343c13f07fc10304cc1cff0ffcfff3cc1
noncomputable def c3574trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfcceff38cf30c38f0eff34332f03bf0e
noncomputable def c3574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3574trl c3574trr
noncomputable def c3574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c3574tl c3574tr
noncomputable def c3574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3574t⟩
theorem c3574tll_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574tll.values = true := by
  decide +kernel
theorem c3574tlr_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574tlr.values = true := by
  decide +kernel
theorem c3574tl_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c3574tll c3574tlr (by decide +kernel) c3574tll_closed c3574tlr_closed
theorem c3574trl_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574trl.values = true := by
  decide +kernel
theorem c3574trr_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574trr.values = true := by
  decide +kernel
theorem c3574tr_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3574trl c3574trr (by decide +kernel) c3574trl_closed c3574trr_closed
theorem c3574t_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c3574tl c3574tr (by decide +kernel) c3574tl_closed c3574tr_closed
noncomputable def c3574 : VerifiedNonhalting4 := ⟨c3574M,
  GhostNGram.check_neverHalts c3574M c3574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3574t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
