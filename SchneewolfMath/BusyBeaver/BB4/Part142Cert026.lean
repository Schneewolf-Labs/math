import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1548M : Machine 4 := unpackMachine4 8527899217
noncomputable def c1548tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x72b82010000000c8040004795201026558f2ba0004d63cac8000158f2ba000d563cae87abf1e32b21eaff18cac87abe7e32b201a780fcaa80000000060132780fcaa87abec632b21eaf80fcac8
noncomputable def c1548tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x93d5c6571f74f57195c7d93d4c6571f40004795b690001cae2da74f53195c7d00131e56d240991f95c3d00347e570f5327f2b8b294c9ecae2ca41a7b2b8b29069fcae2ca4004f2b8b49
noncomputable def c1548tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75062309) c1548tlll c1548tllr
noncomputable def c1548tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x135c12478004f2b691e00120192479327800050e7abe0002478004f2a491e0001cad8e0800072a438200015c10e0bf248000382d3d47e571f5ea4800038200000190e080005716382
noncomputable def c1548tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c9ec6563881a7b1958e24c9f58f155932780fc556069e03f15581a7d63c5567abe7e56519eafb1959467abfc6565180995716d3e0001cadb4980005716d2600355c5b4f9eafc795946
noncomputable def c1548tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1299278110) c1548tlrl c1548tlrr
noncomputable def c1548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2539700968573) c1548tll c1548tlr
noncomputable def c1548trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15f90000483d69f1e5638a4f50000483069f1e5638b5a79f958e24c9f1e5638a5a7c7958e2069e7e5638b5a7f1958e24c9e7e563881a7f1958e2d69ec656389327f1958e2969fc65638a5a79f958e2
noncomputable def c1548trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x264cac78fc00d32b1e3fd3d4001f89c09972b879393d4001f89d5f90007e2702651e55e4c099000379302647e55e4c00056c74830001521d20c000608748300018b1d20c09932b8793
noncomputable def c1548trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13137027) c1548trll c1548trlr
noncomputable def c1548trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x347e55f6c09947957db57e558f195d5f9478c65757e403f195c0991f957db57e5c63195c1ad72b1e3f57e4c63195c00d72b1e3f06b4cac78fc09972b1e3f4cb5cac78fd5f91f8c657
noncomputable def c1548trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x93d5cac7fcf4f572b1ff393d4cac7fce4f50007ff3d3d4001ffcf4f532b1ff34cb5cae1f6c09972b87db0035cae1f6d32d32b87db0264cae1f6c00d32b87db06b4cae1f6c1ad72b87db
noncomputable def c1548trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3564722139) c1548trrl c1548trrr
noncomputable def c1548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1317802810943) c1548trl c1548trr
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2587635570914) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x2b1e00fce570cae2b8b72b68f2a7e578cab195e562cac63c61f8ce318c630003d704e54801900018000), (unpackWindows 12 3 5 0x7abe0d6932d001a57e404c81a7a64fd3d527a80048000), c1548t⟩
theorem c1548tlll_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tlll.values = true := by
  decide +kernel
theorem c1548tllr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tllr.values = true := by
  decide +kernel
theorem c1548tll_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75062309) c1548tlll c1548tllr (by decide +kernel) c1548tlll_closed c1548tllr_closed
theorem c1548tlrl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tlrl.values = true := by
  decide +kernel
theorem c1548tlrr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tlrr.values = true := by
  decide +kernel
theorem c1548tlr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1299278110) c1548tlrl c1548tlrr (by decide +kernel) c1548tlrl_closed c1548tlrr_closed
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2539700968573) c1548tll c1548tlr (by decide +kernel) c1548tll_closed c1548tlr_closed
theorem c1548trll_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548trll.values = true := by
  decide +kernel
theorem c1548trlr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548trlr.values = true := by
  decide +kernel
theorem c1548trl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13137027) c1548trll c1548trlr (by decide +kernel) c1548trll_closed c1548trlr_closed
theorem c1548trrl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548trrl.values = true := by
  decide +kernel
theorem c1548trrr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548trrr.values = true := by
  decide +kernel
theorem c1548trr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3564722139) c1548trrl c1548trrr (by decide +kernel) c1548trrl_closed c1548trrr_closed
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1317802810943) c1548trl c1548trr (by decide +kernel) c1548trl_closed c1548trr_closed
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2587635570914) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 8527907217
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3320ccc80ccd333373032cccc000c1000c003300ccc00cc1
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333cccf33033c0ccf300ccc0f3cc038330eccc380cf3
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 8527939217
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd0ccf7333d033f400c1000c03330cccc0f0c1
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033cc0f3033cf330e00ccb300e0cc38c033
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 8527947217
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cf303cc0cf3ccc3b300e0cc38c033cc0c80cfd333f73330000c03330003040332
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 8527971217
noncomputable def c1552tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff003fc03ff00cfc33f3000fc333f0cccc33c300ccc33030000c030300f0c03f30
noncomputable def c1552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfccb30f2ccccb3c3200cc80f3233ff4ccfd03ff4c0fd03f0400fd033f73032
noncomputable def c1552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1552tll c1552tlr
noncomputable def c1552trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cccc33ccf3b30cecf33b3fce0fc38330eccc3b300eccfcb3ff2cf03b3f0e
noncomputable def c1552trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf3033cc30f33c3ccccf3003cc3f333fcc0cf333cccc0f3333cccc0f
noncomputable def c1552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c1552trl c1552trr
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1552t⟩
theorem c1552tll_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tll.values = true := by
  decide +kernel
theorem c1552tlr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tlr.values = true := by
  decide +kernel
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1552tll c1552tlr (by decide +kernel) c1552tll_closed c1552tlr_closed
theorem c1552trl_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552trl.values = true := by
  decide +kernel
theorem c1552trr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552trr.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c1552trl c1552trr (by decide +kernel) c1552trl_closed c1552trr_closed
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 8527979217
noncomputable def c1553tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x993195cbd0034c6572f53279f8cac0069e7e32b000000003201069ec632b01327f18cac00000000060132780fcaa84c9ec632b001a7f18cac0
noncomputable def c1553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4806491e00135cda478000006438200015cd8e09327800050e0013cae6d2400032b9b690035c6572f40991f95cbd0012cae6d25ea48000382
noncomputable def c1553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41189727421) c1553tll c1553tlr
noncomputable def c1553trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x99000379393d4001f89e4f500004830000321d20c00066c7483069fc6561993279f958664c9ec6561981a7b1958664c9fc6561981a79f95866
noncomputable def c1553trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9972b97db0035cae5f6f4f800fc6570264cae5f6c00d32b97db93e07e3195f4f81f8c657d3e0c63195e4f8718c657d3e1c63195e4f800fc657
noncomputable def c1553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540525110871) c1553trl c1553trr
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91450662) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x7e72b965735cd8fcaf195632a7e338c6318c000e01900018000), (unpackWindows 7 3 5 0x68099034f4c9f27a80048000), c1553t⟩
theorem c1553tll_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tll.values = true := by
  decide +kernel
theorem c1553tlr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tlr.values = true := by
  decide +kernel
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41189727421) c1553tll c1553tlr (by decide +kernel) c1553tll_closed c1553tlr_closed
theorem c1553trl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553trl.values = true := by
  decide +kernel
theorem c1553trr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553trr.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540525110871) c1553trl c1553trr (by decide +kernel) c1553trl_closed c1553trr_closed
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91450662) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 8527987217
noncomputable def c1554tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f4c0fd003043f30cfcc00cc1cccc33c300ccc33030000c030300f0c00f30
noncomputable def c1554tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc03b3c0eccfc803f20cfcb3ff2cc3cb3332cfccb3c32333f7303200ccb3cf2
noncomputable def c1554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1554tll c1554tlr
noncomputable def c1554trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cccc0f3330cf3fce300ccc333ccf3b3cce0cf3b3f0eccc383f0ecc3383fce
noncomputable def c1554trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf33f3ccccf33c3cc0cf30f3cc00f3303c0ff3333ccc3f333fccc30f
noncomputable def c1554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1554trl c1554trr
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1554t⟩
theorem c1554tll_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tll.values = true := by
  decide +kernel
theorem c1554tlr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tlr.values = true := by
  decide +kernel
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1554tll c1554tlr (by decide +kernel) c1554tll_closed c1554tlr_closed
theorem c1554trl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554trl.values = true := by
  decide +kernel
theorem c1554trr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554trr.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1554trl c1554trr (by decide +kernel) c1554trl_closed c1554trr_closed
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 8527995217
noncomputable def c1555tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc33c303f0c0f030000c03030cc0c03c30
noncomputable def c1555tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f400fd303f400c103cc03f30cfcc00cc1
noncomputable def c1555tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c1555tlll c1555tllr
noncomputable def c1555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc38330eccc3b300eccfcb3ff2cf03b30f2ccccb3f32cf0c80cfd333f7303200ccb3cf2
noncomputable def c1555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c1555tll c1555tlr
noncomputable def c1555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc0cf3333cccf33330ccc333303cf3fce3f33b33ce0f33830cecc338f0cecf338c033
noncomputable def c1555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3c03cf30f3cc0cf33c3fcf0f3333cc30f3303fcc0f3003c33f3ccfcccff3f003fc30f
noncomputable def c1555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1555trl c1555trr
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c1555t⟩
theorem c1555tlll_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tlll.values = true := by
  decide +kernel
theorem c1555tllr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tllr.values = true := by
  decide +kernel
theorem c1555tll_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c1555tlll c1555tllr (by decide +kernel) c1555tlll_closed c1555tllr_closed
theorem c1555tlr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tlr.values = true := by
  decide +kernel
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c1555tll c1555tlr (by decide +kernel) c1555tll_closed c1555tlr_closed
theorem c1555trl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555trl.values = true := by
  decide +kernel
theorem c1555trr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555trr.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1555trl c1555trr (by decide +kernel) c1555trl_closed c1555trr_closed
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 9807843217
noncomputable def c1556tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66d03824b9a0001438000006438200019cda145aa4800038200013b10e08004cf3683900139cda0e400042762010000000060000000032014b9a03da0a40971f36851
noncomputable def c1556tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12e69f39cda051a7ce73692e6c279cda4b9a03e736814680f9cda051b09e7368004e6d09ba751a001f36800066d0a2600133b11c78004e6d071e025c7b428d92e6da13cda
noncomputable def c1556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208370974) c1556tll c1556tlr
noncomputable def c1556trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12ea00f9b37025d09e6cddcd50007b27025c000da4c09742766930001684ec9c0000c874830001621d20c146e739cda051b3ce73692e6e739cda7354000120c0005a07483
noncomputable def c1556trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25d9cd9b0c00a67366c300287cd9b0c0974f366c300293cd9b0c00a6739b374ba803d9b0c00a4f39b3700287ce6cdc0974f39b37025d9ce6cdc0971f366c3
noncomputable def c1556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40566496055) c1556trl c1556trr
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298908028122) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x67399e727ce613c80f9ce6d3cd8f9b427601ed684f36800079d8801900018000), (unpackWindows 7 3 5 0x975000a012e4b9ae6a80048000), c1556t⟩
theorem c1556tll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tll.values = true := by
  decide +kernel
theorem c1556tlr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlr.values = true := by
  decide +kernel
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208370974) c1556tll c1556tlr (by decide +kernel) c1556tll_closed c1556tlr_closed
theorem c1556trl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trl.values = true := by
  decide +kernel
theorem c1556trr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trr.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40566496055) c1556trl c1556trr (by decide +kernel) c1556trl_closed c1556trr_closed
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298908028122) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 14927843237
noncomputable def c1557tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320c30730c1cc0c800c1000c0c030cc03300c1
noncomputable def c1557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c3b030e30c3b300e30ccbc3320c038030e
noncomputable def c1557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1557tll c1557tlr
noncomputable def c1557trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3c03ccc0f3f03ccc033ccc38f30efcc3800f3
noncomputable def c1557trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fffcf3303ff3cf3333cfccf30f3ccfcf3
noncomputable def c1557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1557trl c1557trr
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1557t⟩
theorem c1557tll_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tll.values = true := by
  decide +kernel
theorem c1557tlr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tlr.values = true := by
  decide +kernel
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1557tll c1557tlr (by decide +kernel) c1557tll_closed c1557tlr_closed
theorem c1557trl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557trl.values = true := by
  decide +kernel
theorem c1557trr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557trr.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1557trl c1557trr (by decide +kernel) c1557trl_closed c1557trr_closed
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 14927843257
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff033cc00ff300cf300e0cc38c0f3cc0c800c10c0cb300c000c0300c300040332
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 14927843277
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0380332cc038c032000c3300c003073032
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fc0cf3303fc30f3300cfc033303cf30f3
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 14927843297
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3303fc330e300ccc0f3cc0c80332000c3300c00307300e
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 14927843377
noncomputable def c1561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233300c1c304f0c00c0c0cf033f0c
noncomputable def c1561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03b00e3038cf2ccc8f32fcc800e
noncomputable def c1561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1561tll c1561tlr
noncomputable def c1561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc333cccc033cc38f0efc3b033
noncomputable def c1561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfffcff0fff0ff33cfcf303fccff
noncomputable def c1561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1561trl c1561trr
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1561t⟩
theorem c1561tll_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tll.values = true := by
  decide +kernel
theorem c1561tlr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tlr.values = true := by
  decide +kernel
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1561tll c1561tlr (by decide +kernel) c1561tll_closed c1561tlr_closed
theorem c1561trl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561trl.values = true := by
  decide +kernel
theorem c1561trr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561trr.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1561trl c1561trr (by decide +kernel) c1561trl_closed c1561trr_closed
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 14927843457
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3303fcc033cc038330e303cf303200cc8f001000c3303c00304300e
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 14927843477
noncomputable def c1563tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304cfcf3f0f3c00c0c3cf0f3f3c
noncomputable def c1563tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cb33230cbc320cc8f32
noncomputable def c1563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1563tll c1563tlr
noncomputable def c1563trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3cf033f038f0efc3b333
noncomputable def c1563trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c1563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1563trl c1563trr
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1563t⟩
theorem c1563tll_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tll.values = true := by
  decide +kernel
theorem c1563tlr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tlr.values = true := by
  decide +kernel
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1563tll c1563tlr (by decide +kernel) c1563tll_closed c1563tlr_closed
theorem c1563trl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563trl.values = true := by
  decide +kernel
theorem c1563trr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563trr.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1563trl c1563trr (by decide +kernel) c1563trl_closed c1563trr_closed
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 14927843497
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03bf03200cc800c1000c3303cfc0f33032
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fcc0ff3c3fcc0f3300ccf033fc0cc0cf3
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 14927843597
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0efcc8cf2ccc8c320cc8f320307f3c33f3c3c00c0c3c3cf30c1
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff33fc0ffc3ffcff33cc0f3c3cf0333c3bf0ecccfcf3
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 16207851217
noncomputable def c1566tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332cc307300dcc0cb00c1000c0c0300030430c1
noncomputable def c1566tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c3b030e30c3b300e30ccbc3320c038030e
noncomputable def c1566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1566tll c1566tlr
noncomputable def c1566trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3c03ccc0f3f03ccc033ccc38f30efcc3800f3
noncomputable def c1566trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fffcf3303ff3cf3333cfccf30f3ccfcf3
noncomputable def c1566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1566trl c1566trr
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1566t⟩
theorem c1566tll_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tll.values = true := by
  decide +kernel
theorem c1566tlr_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tlr.values = true := by
  decide +kernel
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1566tll c1566tlr (by decide +kernel) c1566tll_closed c1566tlr_closed
theorem c1566trl_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566trl.values = true := by
  decide +kernel
theorem c1566trr_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566trr.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1566trl c1566trr (by decide +kernel) c1566trl_closed c1566trr_closed
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 21327859217
noncomputable def c1567tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc033403cdc0304000d00337f3f00000733f0000c033f03cfc000c1
noncomputable def c1567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcb0032cff34ffcdfff34cfcdf3f340fcd30f37c3cdc3f343fcd
noncomputable def c1567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1567tll c1567tlr
noncomputable def c1567trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc00f3ccc38f30efcc38300ecc038c33200ccb0332f0cc8330e
noncomputable def c1567trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0ffcf3ccfcf3ff3ccccf3f33cc0cf3303cfc0f3c33cc3cf3
noncomputable def c1567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1567trl c1567trr
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1567t⟩
theorem c1567tll_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tll.values = true := by
  decide +kernel
theorem c1567tlr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tlr.values = true := by
  decide +kernel
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1567tll c1567tlr (by decide +kernel) c1567tll_closed c1567tlr_closed
theorem c1567trl_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567trl.values = true := by
  decide +kernel
theorem c1567trr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567trr.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1567trl c1567trr (by decide +kernel) c1567trl_closed c1567trr_closed
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 21327867217
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x64643826a920000e08000006438202607dcdd640981f33b3502615dcecd409857737590000000c805306babb9a84c2ceaee6a130680f99a8000000006000003ab91804c2c03ee6a00005723201
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x21654dd5def8594001f79e0d54dd5de78354001f29c098000369302615c8da4c0004dd5ca78354000120d30b00f954e4c2ceaed538004e46481e4c1aeae5438004806481e0013b9bab080000c87483
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307414889742) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1d5d80fb757203e66ead7733ee7b9b8003e46400c95c8c0018000), (unpackWindows 6 3 5 0x130b01304c1b06a80048000), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307414889742) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 21327875217
noncomputable def c1569tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x35ffb638000000032010035dfb63800991fad8e00265dfb63800997fed8e04c9ffffeaa1327f7ffaa8069fdffeaa13279fbfaa80000000060132780fdaa8069e7efeaa01a7ffffaa8
noncomputable def c1569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12d8da4780003636d264c9e000143800000643820000d8d8e08004806491e0001f6c6da4004f5b1b490013f6c6d240997ff5c3d0265dfd70f400d77f5c3d0035ffd70f5ea48000382
noncomputable def c1569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41103875133) c1569tll c1569tlr
noncomputable def c1569trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x93d47effedf4f51fbffb793d403f7edc099000379393d4001fa9f4f500fdfb70000321d20c1a7ffed54693d4000120c1a7f7ed546069e7eb5519327f7ed5464c9fffb551800046c7483
noncomputable def c1569trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x265f6c5f6c00d7db17db0265d6c5f6d32c7fff6d706b1fffdb5c00d75b17db4cb1dffdb5d32c1fbf6d706b07efdb5f4f57ffffb7d3d5dfffede4f57ffffb74cb003f5b5c1ac77ff6d7
noncomputable def c1569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2539793678263) c1569trl c1569trr
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316306474310) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3ffff7ff3f7e03f5b1b7db1eb63ffb7bf69fad000e01900018000), (unpackWindows 7 3 5 0x68099034f4c9f27a80048000), c1569t⟩
theorem c1569tll_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tll.values = true := by
  decide +kernel
theorem c1569tlr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tlr.values = true := by
  decide +kernel
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41103875133) c1569tll c1569tlr (by decide +kernel) c1569tll_closed c1569tlr_closed
theorem c1569trl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569trl.values = true := by
  decide +kernel
theorem c1569trr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569trr.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2539793678263) c1569trl c1569trr (by decide +kernel) c1569trl_closed c1569trr_closed
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316306474310) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 21327891217
noncomputable def c1570tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf0cf3c33f300c3c330f0cccc00f30000c003300ccc03f30
noncomputable def c1570tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcd33f34cccd00f34c3cd003040cc1ccfc03ff0cffc00ccd
noncomputable def c1570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1570tll c1570tlr
noncomputable def c1570trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fce300cf30cecf33b33ceccc383f0e00ccb300e0cc3b3f0e
noncomputable def c1570trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffccf3f303fcccff33fccc03f033ccccf330fccc33f
noncomputable def c1570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1570trl c1570trr
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1570t⟩
theorem c1570tll_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tll.values = true := by
  decide +kernel
theorem c1570tlr_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tlr.values = true := by
  decide +kernel
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1570tll c1570tlr (by decide +kernel) c1570tll_closed c1570tlr_closed
theorem c1570trl_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570trl.values = true := by
  decide +kernel
theorem c1570trr_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570trr.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1570trl c1570trr (by decide +kernel) c1570trl_closed c1570trr_closed
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 21327899217
noncomputable def c1571tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x981fb3b350000000c8040003f7320102607dcecd5306cdfd9a80000000060130680fb9a84c1a03f66a00004dfb9e0
noncomputable def c1571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4ed4c264c1a0001438004806481e0013b99207800000643820013b9da904004f676a416a920000e080006e64382
noncomputable def c1571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40868985653) c1571tll c1571tlr
noncomputable def c1571trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9800036938354000120c0000c874830001321d20c1869fb37da4c1b37ed5381869f737da061afdcdf68186bfb37da
noncomputable def c1571trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20d5766feef0031d9d9b4e0d50007eef8355b9bfbbc00c766fdb70260fdcda4e0d50007da70031b9bf6dc00c6e766d3
noncomputable def c1571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40835167891) c1571trl c1571trr
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307415917902) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4dfd01fb37ec07df676dcecfeccfd9bf733ee7d9bf7378007dcc801900018000), (unpackWindows 6 3 5 0xc01304c1b06a80048000), c1571t⟩
theorem c1571tll_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tll.values = true := by
  decide +kernel
theorem c1571tlr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tlr.values = true := by
  decide +kernel
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40868985653) c1571tll c1571tlr (by decide +kernel) c1571tll_closed c1571tlr_closed
theorem c1571trl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571trl.values = true := by
  decide +kernel
theorem c1571trr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571trr.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40835167891) c1571trl c1571trr (by decide +kernel) c1571trl_closed c1571trr_closed
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307415917902) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 21327907217
noncomputable def c1572tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff00030433f0ccfc03ff00f3c33cf0000c030f0cc3c003f0
noncomputable def c1572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0380f320fccb3f3233f37303200f34c3cd03f340332
noncomputable def c1572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1572tll c1572tlr
noncomputable def c1572trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf3fce300ccc0f3cc33b3cceccc383f0ecfc3b33ce
noncomputable def c1572trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc0cff333fcc3ff30cfccf3f30fcccff3300fcc0ff
noncomputable def c1572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1572trl c1572trr
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1572t⟩
theorem c1572tll_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tll.values = true := by
  decide +kernel
theorem c1572tlr_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tlr.values = true := by
  decide +kernel
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1572tll c1572tlr (by decide +kernel) c1572tll_closed c1572tlr_closed
theorem c1572trl_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572trl.values = true := by
  decide +kernel
theorem c1572trr_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572trr.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1572trl c1572trr (by decide +kernel) c1572trl_closed c1572trr_closed
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 21327939217
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff7f3fd03ff733fdfc3f433fd3cff7f03dfc00400c13cfc000300cfc333f0fcfc0f0fd
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03fc0cf3303ffc0330cc38c033303ccf00e00ccb300effff43ffdcfff4fffdcc0cbf00e
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 21327947217
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fcc0f3033cf33ce0cc3833ce300cc033233ff730320030400300cfc333f003ff7300e
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 21327971217
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc8cffdcc0c8c3fd03f0403fd03ff73ff003fc03ff00cfc000300c3c330f0ccfc000c1
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff303fcc3ff33fcc0cf330fccc03f300cf33cecff383f0ecc038330ecc338c0f3
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 21327979217
noncomputable def c1576tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9935b5cbd0034d6d72f53279fadac0069e7eb6b000000003201069ed6b6b01327f5adac00000000060132780fdaa84c9ed6b6b001a7f5adac0
noncomputable def c1576tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4806491e00135cda478000006438200015cd8e09327800050e0013dae6d2400036b9b690035d6d72f40991fb5cbd0012dae6d25ea48000382
noncomputable def c1576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41194052797) c1576tll c1576tlr
noncomputable def c1576trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x99000379393d4001fa9e4f500004830000321d20c00066c7483069fd6d61993279fb58664c9ed6d61981a7b5b58664c9fd6d61981a79fb5866
noncomputable def c1576trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9976b97db0035dae5f6f4f800fd6d70264dae5f6c00d36b97db93e07eb5b5f4f81fad6d7d3e0d6b5b5e4f875ad6d7d3e1d6b5b5e4f800fd6d7
noncomputable def c1576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540529440471) c1576trl c1576trr
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91450662) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x7ef6b96d735cd8fdaf5b56b6a7eb7ad6b5ad000e01900018000), (unpackWindows 7 3 5 0x68099034f4c9f27a80048000), c1576t⟩
theorem c1576tll_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tll.values = true := by
  decide +kernel
theorem c1576tlr_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tlr.values = true := by
  decide +kernel
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41194052797) c1576tll c1576tlr (by decide +kernel) c1576tll_closed c1576tlr_closed
theorem c1576trl_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576trl.values = true := by
  decide +kernel
theorem c1576trr_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576trr.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540529440471) c1576trl c1576trr (by decide +kernel) c1576trl_closed c1576trr_closed
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91450662) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 21327987217
noncomputable def c1577tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc103fc03ff0cffc033f0000c030f0cc3c333f0
noncomputable def c1577tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff200cc80f3203fc8cffd00ff4c3fd03ff73032
noncomputable def c1577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1577tll c1577tlr
noncomputable def c1577trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033ccf383fcecff3b30cecc038330e0fc3833ce
noncomputable def c1577trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff303fcc3ff03ffccff3033ccc3f303fccc03f
noncomputable def c1577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1577trl c1577trr
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c1577t⟩
theorem c1577tll_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577tll.values = true := by
  decide +kernel
theorem c1577tlr_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577tlr.values = true := by
  decide +kernel
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1577tll c1577tlr (by decide +kernel) c1577tll_closed c1577tlr_closed
theorem c1577trl_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577trl.values = true := by
  decide +kernel
theorem c1577trr_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577trr.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1577trl c1577trr (by decide +kernel) c1577trl_closed c1577trr_closed
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
