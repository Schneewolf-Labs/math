import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c824M : Machine 4 := unpackMachine4 16108849537
noncomputable def c824tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22563945ae12b700728a4000916d22912b745b48a400003945a400003691690000000006008938000180724e000060000200728a4
noncomputable def c824tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16e4ca2da2d0112000e4756e4800391d011328b68b40004a2d2012256da45ae1c95b6916b80000000c804000522d201
noncomputable def c824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964291462840) c824tll c824tlr
noncomputable def c824trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12b7000048e225748b5d45c95d22d75100080001238895ca2d7515b9348b68b489580037497256000dd25c95ca2d751
noncomputable def c824trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16e4c5b45c7011201c971d6e480725c7011316d171c04480003834adc39452d800236914b64adcda452d96e48000383
noncomputable def c824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 551883958) c824trl c824trr
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18473998893) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b6801c9b488e51a45b28b40018000), (unpackWindows 7 3 5 0x95b9c95912b5b9202240020000), c824t⟩
theorem c824tll_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tll.values = true := by
  decide +kernel
theorem c824tlr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tlr.values = true := by
  decide +kernel
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964291462840) c824tll c824tlr (by decide +kernel) c824tll_closed c824tlr_closed
theorem c824trl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824trl.values = true := by
  decide +kernel
theorem c824trr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824trr.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 551883958) c824trl c824trr (by decide +kernel) c824trl_closed c824trr_closed
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 2) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18473998893) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 748849557
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f033cfcf3cf000c3c30fcc3ff0
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333cc03e0304ccd3f3433e
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 749009577
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cc0cc2000f800c1000c0f03000cf030cd
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 749169577
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c00304fff03f3c0f3f000cf0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f33030f830330f0cc3fcd033083ccd03c3430cd0cf34003e
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 749969577
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc00c203308003e00c0400c1000c0f03000cf030cd
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 750129577
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc10c334033c3cfc0fff003cf0ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f33030f830330f0cc03020330800020cf343fcd03008003e
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 750769577
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300d03cf000c1030f0fff0000f0033c3f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc3f330c0cc003e030f83c33003c833cd0ff3430cd0cc343f0d0f3340cf2
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 2) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 751729577
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc03f203fc8003e0030430cd000c0f03000cf00cf2
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 3308849597
noncomputable def c832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f30f3c033000c0c30f0c0f30
noncomputable def c832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x37ffc0307f3cf0f033c3cf3cfc
noncomputable def c832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c832tll c832tlr
noncomputable def c832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb3cd3f370cd0c3730d0334ccd
noncomputable def c832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0cf333ccf330ccf3303ccff3
noncomputable def c832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c832trl c832trr
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832tll_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tll.values = true := by
  decide +kernel
theorem c832tlr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tlr.values = true := by
  decide +kernel
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c832tll c832tlr (by decide +kernel) c832tll_closed c832tlr_closed
theorem c832trl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832trl.values = true := by
  decide +kernel
theorem c832trr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832trr.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c832trl c832trr (by decide +kernel) c832trl_closed c832trr_closed
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 4588849597
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03e00cfb30cd0030430cd000f8c33c0ccf0f03c000c0f03000cf0f33c
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccf0c33f30cf0333c0cf30f3cc30f30c0cf3033cc3cf3cf3
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 2) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 16108849597
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0340c13037cfc3cf3f3cfff3c3c00f0c3cf3c0030f0c3f30ffc033c
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03fccff33ccf3303ccff30cfbfcd00fbccdfc34ccd3f34c33
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 17388849597
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfbf03e3c33400c10c337f0cd3ccf0033c0ccf3f030000c0f030fc0f3f33c
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcffff3fc0cff3c3fff0ff0f3fcf0f3fc3cc30333ccfbf33efc0cc0cf3
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 2) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 2) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 2) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 2029017217
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f0730c100f0700c1cf00400c10c304cc01030070c01003c00030300c0f030c03c03c01
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0c0cf3033003f8003e300fb00fec0c0b30cd00c08c30d00c37030d0c334c302
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50113) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 2) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50113) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 3309017217
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf04cc010030700c1300040c01000c0f030003c30c01
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c003e003f83033c0008030200c37030d0c3370302
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 2) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 4589017217
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c100f04cc010030700c1003c00c01000c300303c0c30c01
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c03c003ec00f800fe30008030200c37030d0c3370302
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 2) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 9709017217
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c00fe0c0cc03020c3340002000f8000d0030403c10000400303c0c000f003004030d
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 10989017217
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c03c003e0c3340302003f800c100f0400f0000c0f03003004030d
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 14829017217
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c0fc003e0c3340302003f800c100f0400f0000c0f03003004030d
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 2) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 16109017217
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030403c1f300400c1c0304f00103004f030000c30030003c30c01
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c0fc003ec00f800fef0008030200c37030d0c3370302
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 17389017217
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3c100f0703c1c0304fc0100304f0c1c300700f003004f030000c3c030003c3cc01
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f0c0cf3033003f8003ef00fb00fec0c08f00200c0830cdc0c37c30dcc337c302
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fcc00), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 2) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 23789017217
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c0fc003e0c3340302003f800c100f0400f0000c0f03003004030d
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 749177217
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330c3340302000f800c1000c0f03003004030d
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 2) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 749337217
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc030200308003e00304030d000c0f0300300430cd
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 749497237
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c1cc30400c10f0073c01c03040c01c3004f030000c0c0300c030cc01
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03cc3033000f8c03ecc0cc0302c0c0830cdc0c34c30dcc334c302
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 749497337
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc00f30c3340302000f80c0100304000c000c0f0300c030030d
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 749497377
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033003cc30cd00c08003e0300400c1000c0f0300c030030d
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 749497437
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033003cc30cd00c08003e0300400c1000c0f0300c0f0030d
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 749817217
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc100c34fff03f3c0f3f003004f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f33030f830330f0cc030203c0833cd0c3343ccd0ff34003e
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 750137217
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d03c340c013cfc0fff000304ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33330fccc3033000f80c3e0f0cc0c0200c083fcd0f33433cd000080f02
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 750617237
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf01003040f01c3004cc01c3c04c00c0c330f030000c300300c3c00c01
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003e0c0cf03f2c0cc803f2000f803cdc0f37030d30304030d0c3340332
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 750617257
noncomputable def c854tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3001cc00730cccc03030cc3000430f0cc3c33030000c030303c0c0300c
noncomputable def c854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf010fc040f010cc073301c3c040301c0c043c01c3004cc01cf004c301
noncomputable def c854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3073) c854tll c854tlr
noncomputable def c854trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cdc0f3430cdc0334c0cdcc337030d30c34c00d0030700c100c3400cd
noncomputable def c854trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3e0c0cf03f2303c803f230fc8c332003c80332c00c8c032c0ccb00f2
noncomputable def c854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c854trl c854trr
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212737) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x330ccc00), c854t⟩
theorem c854tll_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tll.values = true := by
  decide +kernel
theorem c854tlr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tlr.values = true := by
  decide +kernel
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3073) c854tll c854tlr (by decide +kernel) c854tll_closed c854tlr_closed
theorem c854trl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trl.values = true := by
  decide +kernel
theorem c854trr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trr.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c854trl c854trr (by decide +kernel) c854trl_closed c854trr_closed
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212737) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 750617277
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f01003040f010f0073c010fc0430cccc33030f0000c0f030cc3c00c01
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033cc0cc003e00fc8c3f2300f8c3cd00ccb30cd30c3430cd00f34c332
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 750617337
noncomputable def c856tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c856tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330f0c3033c0c0c33f0c
noncomputable def c856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c856tll c856tlr
noncomputable def c856trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3233343cd3f3430d000430103040cd
noncomputable def c856trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e03c83f200f8c33
noncomputable def c856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c856trl c856trr
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856tll_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tll.values = true := by
  decide +kernel
theorem c856tlr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tlr.values = true := by
  decide +kernel
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c856tll c856tlr (by decide +kernel) c856tll_closed c856tlr_closed
theorem c856trl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856trl.values = true := by
  decide +kernel
theorem c856trr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856trr.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c856trl c856trr (by decide +kernel) c856trl_closed c856trr_closed
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 750617457
noncomputable def c857tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f0303ccc0f030fc3c0c030f0000c03030cc0c330f0
noncomputable def c857tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0034ff0100304000d00c04f3013c0040c013f0040f01
noncomputable def c857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c857tll c857tlr
noncomputable def c857trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3430cdcc33403cdf0c3400cdcc034f00d00c37c0cd
noncomputable def c857trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303300fcbc3f2000f800f2f00c80332f0ccbc0f2
noncomputable def c857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c857trl c857trr
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0xfcc3f00), c857t⟩
theorem c857tll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tll.values = true := by
  decide +kernel
theorem c857tlr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlr.values = true := by
  decide +kernel
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c857tll c857tlr (by decide +kernel) c857tll_closed c857tlr_closed
theorem c857trl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trl.values = true := by
  decide +kernel
theorem c857trr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trr.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c857trl c857trr (by decide +kernel) c857trl_closed c857trr_closed
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 750617477
noncomputable def c858tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2699da348b003a768d22c2699d2348b09a6638d22c00e98e348b003a748d22c00e9d1948b09a6766522c12b38000180000000006008b380001809a6746522c00e9d9948b0
noncomputable def c858tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3a748d1312699da344c49a6638d13100e98e344c49a6748d13100e9d1944c49a6766513100e980034c403a63c5a2c269980034c49a6746513100e9d9944c4
noncomputable def c858tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652560779440) c858tlll c858tllr
noncomputable def c858tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9a6766518940e9d9946259a56000f076699d19462503a74651894000000320100003c59c4669980038e09a663c593100e98f164c403a6000e3800458003c1d
noncomputable def c858tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x14651ce40005994739000801e2cb53348078b2d74d201e2cb40e9da346259a663c598940e9d23462503a638d1896699d2346259a6768d18940e98f16625
noncomputable def c858tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652559853093) c858tlrl c858tlrr
noncomputable def c858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62774265028) c858tll c858tlr
noncomputable def c858trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13348071a4d74d201c6935d34e2cca4d001d1a32935334e2cca4d001d8b32934007328ca4d4cd31a32935334b28ca4d000148d1ce40005a3473974d2ca32935d34c68ca4d
noncomputable def c858trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cd20001639d34800058e74d38b4693400762d1a4d00080001639d34c691a4d001d1a469340073291a4d4cd2ca46935d34b291a4d4cd31a46935334e2d1a4d
noncomputable def c858trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879513677) c858trll c858trlr
noncomputable def c858trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1c01c6749334b2919d2001d8b3274933480719d274d201c6748007468c9d24cd38b32749334c68c9d274d2ca32748007328c9d274d31a32749d34e2cc9d2
noncomputable def c858trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1160000e0e69580003834cd201e2769d3480789da001c01e2769334e2d19d274d38b46749d34c6919d2001cca46749334c6919d2001d1a4674800762d19d2
noncomputable def c858trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007010712018) c858trrl c858trrr
noncomputable def c858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319815924178) c858trl c858trr
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14894905) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xf03c5ad1a52341c6966528ca62d18d22ca44038e2cc8d18ca300018000), (unpackWindows 9 3 5 0x1d39a66003a695808b74d299a40020000), c858t⟩
theorem c858tlll_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tlll.values = true := by
  decide +kernel
theorem c858tllr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tllr.values = true := by
  decide +kernel
theorem c858tll_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652560779440) c858tlll c858tllr (by decide +kernel) c858tlll_closed c858tllr_closed
theorem c858tlrl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tlrl.values = true := by
  decide +kernel
theorem c858tlrr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tlrr.values = true := by
  decide +kernel
theorem c858tlr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652559853093) c858tlrl c858tlrr (by decide +kernel) c858tlrl_closed c858tlrr_closed
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62774265028) c858tll c858tlr (by decide +kernel) c858tll_closed c858tlr_closed
theorem c858trll_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trll.values = true := by
  decide +kernel
theorem c858trlr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trlr.values = true := by
  decide +kernel
theorem c858trl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879513677) c858trll c858trlr (by decide +kernel) c858trll_closed c858trlr_closed
theorem c858trrl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trrl.values = true := by
  decide +kernel
theorem c858trrr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trrr.values = true := by
  decide +kernel
theorem c858trr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007010712018) c858trrl c858trrr (by decide +kernel) c858trrl_closed c858trrr_closed
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319815924178) c858trl c858trr (by decide +kernel) c858trl_closed c858trr_closed
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 2) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14894905) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 750777217
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d0030430c1cc3043c01000c0f030030073c01
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ccc03e0c0ccc3320c33730cd00cc8003e
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 2) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 750937217
noncomputable def c860tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x41ce5290014e739cd5ad68072825000801ca0954d680728250000e7394a40000e505110112000e475a9380001800000000060089380001800000000c805ad4800391d
noncomputable def c860tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x29a3941cd54d68e50735029b2839cd54d6ca0e7356b5b2839cd54d6c1ce7356b5b0739cd400541ce735535ae739cd5ad6b9ce735029b0739cd40054a0e735
noncomputable def c860tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44755117877) c860tll c860tlr
noncomputable def c860trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b5b0739ae80054a0e6ba00150739ae80a6c1ce6ba535b0739ae80a6b9ce6ba535ae739ae9ad6800048e000800012394d6800048e0014e739ae9ad6b9ce6ba
noncomputable def c860trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1120000e0dad480003836b5a01c9b080a680036ca6b5a000db29ad68e506ba001401c9b080a68e506ba535b2839ae9ad6ca0e6ba535a3941ae94d680726c2
noncomputable def c860tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44772157114) c860trl c860trr
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844300810037) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c87284a0e839ce7380018000), (unpackWindows 8 3 5 0x6b5aa6b40a6800a6b5202240020000), c860t⟩
theorem c860tll_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tll.values = true := by
  decide +kernel
theorem c860tlr_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tlr.values = true := by
  decide +kernel
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44755117877) c860tll c860tlr (by decide +kernel) c860tll_closed c860tlr_closed
theorem c860trl_closed : every (GhostNGram.checkLocal c860M c860S 2) c860trl.values = true := by
  decide +kernel
theorem c860trr_closed : every (GhostNGram.checkLocal c860M c860S 2) c860trr.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44772157114) c860trl c860trr (by decide +kernel) c860trl_closed c860trr_closed
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 2) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844300810037) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 751097237
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3400c13c304030d3c0300c01000c3c0303c0c0fc01
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f30c0cf30330c3cc003ecc3340332f0ccbc03e
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 751097257
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c1c3007cc0100307c001000c0f0303c0300c01
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cc003e0c0cc0332c0c3430cdc00cb0332
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 751097277
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd00304030df0c340c01000c0f0303c030fc01
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cf30330c3cc003ef00c80332f0cc83033
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 751097337
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc0320cc8ccd030430d3f3403e
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 751097357
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30400df333fcc0007ff0f033f3000c3c30f3c3f0c
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc0320cc8ccd0c34f0d3f3403e
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 751097377
noncomputable def c866tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf333cf000c3c30fcc3ff0
noncomputable def c866tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0d030400d303430d
noncomputable def c866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c866tll c866tlr
noncomputable def c866trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf83323f37fcd00c803e
noncomputable def c866trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff3330cfc333ccccf3
noncomputable def c866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c866trl c866trr
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866tll_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tll.values = true := by
  decide +kernel
theorem c866tlr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tlr.values = true := by
  decide +kernel
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c866tll c866tlr (by decide +kernel) c866tll_closed c866tlr_closed
theorem c866trl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866trl.values = true := by
  decide +kernel
theorem c866trr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866trr.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c866trl c866trr (by decide +kernel) c866trl_closed c866trr_closed
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 751097437
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0307ffc000400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f3300c8fcdff34ccd3c37f0df334332
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 751097457
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c37fc0100304030dfc0040c01000c0f0303c0f0fc01
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f30c0cf30330c3cfc332cc337c03200cc8003e
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 2) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 751097477
noncomputable def c869tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x175b8f985cc856e3e6173175bcf989b85d6eee626e215bbb989b8856f3e626e215b800058c5d6e3e626e08d480001800000000060167480001805d6e000163215b8f989b8
noncomputable def c869tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x215bbb9872d5d6f3e61cb615b8f9872d011a000f89575b8f9872d5d6eee61cb40000f9a811add601f307615bcf985cc856eee6173175bcf985cc0000000c806eb38003e25
noncomputable def c869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1605172299212) c869tll c869tlr
noncomputable def c869trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b75800038200080001a3aebaf313e5dbaebcc3b97410af30ee5d042bcc4f97400861dcc55add789f31540004f98841000801f34d40003b98841add78773154008627cc55
noncomputable def c869trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ebaf313bf3042bcc4efceebaf30ebf3baea000efcc10a8003bf3042bcc3afcc008007caeabace000120eb75e27cae2add78772b8800861dcae2002189f2b880468000483
noncomputable def c869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986479176418) c869trl c869trr
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292388038445) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x313e61dc00f93e61dcc0f98e627cc380018000), (unpackWindows 10 3 5 0x215baeb7042b75d4008008dadd7759c0020000), c869t⟩
theorem c869tll_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tll.values = true := by
  decide +kernel
theorem c869tlr_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tlr.values = true := by
  decide +kernel
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1605172299212) c869tll c869tlr (by decide +kernel) c869tll_closed c869tlr_closed
theorem c869trl_closed : every (GhostNGram.checkLocal c869M c869S 2) c869trl.values = true := by
  decide +kernel
theorem c869trr_closed : every (GhostNGram.checkLocal c869M c869S 2) c869trr.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986479176418) c869trl c869trr (by decide +kernel) c869trl_closed c869trr_closed
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 2) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292388038445) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 751097497
noncomputable def c870tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d3ae99a8b0aa6a01ea2c1d3a807a8b0aa6ba66a2c2a9a800048c00000000602a93800018022ce0000601d3a800048c
noncomputable def c870tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf58711aa6ba8e9311d3aea3a4c40000000c806a9ae99a4c474eba8ea2c2a9a807a4c474ea01e9311d3ae99a4c4
noncomputable def c870tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927802689712) c870tlll c870tllr
noncomputable def c870tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2007ac2d74eba669896a9aea3a62574eba8e9895d3a807a6259d52000f4740458003d1daa6a01e9896a9ae99a625
noncomputable def c870tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe9b34cd5503a63d33555354b34cd559d52cd335553548f4cd5500011d59ce4007699ab4d001da8ead367548f4cd55
noncomputable def c870tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53831481) c870tlrl c870tlrr
noncomputable def c870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328352869661) c870tll c870tlr
noncomputable def c870trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1354c751d554d52cd47556754b351d5503a6cd475567548f51d559d531d335540e9c74cd554d523d475540e98f51d55
noncomputable def c870trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13548003aeb4d520000e0e754800038301160000e0c0076a3a9da03a71d47554002000058e001da66a768007007a9e2
noncomputable def c870trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2702817172821) c870trll c870trlr
noncomputable def c870trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2754c74caeb9d52cd32bac0e9b34caeb4d531d32bac0e98f4caeb03a6000ebad3548f4caeb9d523d32bad354b34caeb
noncomputable def c870trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe9c751aeb03a6cd46bad354c751aeb9d531d46bad354b351aeb4d523d46bae7548f51aeb03a63d46bae754b351aeb
noncomputable def c870trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62754441963) c870trrl c870trrr
noncomputable def c870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2702742403819) c870trl c870trr
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328427617621) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a8eb4cd007a8ea2cd447a8c74c66983d300018000), (unpackWindows 9 3 5 0x3a75aa6a074c007008b9d529aa40020000), c870t⟩
theorem c870tlll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlll.values = true := by
  decide +kernel
theorem c870tllr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tllr.values = true := by
  decide +kernel
theorem c870tll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927802689712) c870tlll c870tllr (by decide +kernel) c870tlll_closed c870tllr_closed
theorem c870tlrl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlrl.values = true := by
  decide +kernel
theorem c870tlrr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlrr.values = true := by
  decide +kernel
theorem c870tlr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53831481) c870tlrl c870tlrr (by decide +kernel) c870tlrl_closed c870tlrr_closed
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328352869661) c870tll c870tlr (by decide +kernel) c870tll_closed c870tlr_closed
theorem c870trll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trll.values = true := by
  decide +kernel
theorem c870trlr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trlr.values = true := by
  decide +kernel
theorem c870trl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2702817172821) c870trll c870trlr (by decide +kernel) c870trll_closed c870trlr_closed
theorem c870trrl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trrl.values = true := by
  decide +kernel
theorem c870trrr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trrr.values = true := by
  decide +kernel
theorem c870trr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62754441963) c870trrl c870trrr (by decide +kernel) c870trrl_closed c870trrr_closed
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2702742403819) c870trl c870trr (by decide +kernel) c870trl_closed c870trr_closed
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328427617621) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 751097557
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf30cc803e3334fcd00c833e
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 3311417217
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x30990ed46394c9c01da8948990ed46399392000ec740000ed46110112000ec740020076a250000000c8048990ed15b0c2643b456c1c93800018000000000600893800018000003b456c00005a2b201
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11201da51d384807694701120000e0c00600768d24c9801da34a4e4800038322703b452b9327000048e00083b452bb09900037594e1368af12489900037590008000123b09c0ed14ae
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18482379849) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b440018000), (unpackWindows 10 3 5 0x309c1138c26444c93272709939202240020000), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18482379849) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 4591417217
noncomputable def c873tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c12f5bd780044806fbc04c1201bef00044bd6f5e00000f5bd6c00000e8f5b0000000006008938000180824e00006000003eef5b0
noncomputable def c873tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfbc98440005deb2010000f5c98440000e926110000000c8040002deb2014c123a3d780044beef5e04c12fbbd78000051eb201
noncomputable def c873tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18403096032) c873tlll c873tllr
noncomputable def c873tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x826177ae49609851eb925000977ae4948985deb9258260b7ae49400251eb9254c12000e8740022deb9252260b7ae49489851eb925
noncomputable def c873tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x112fbcb105304bd72c4101123a4b1053048e92c41226037de4960980df7925226001d24960980074925000837de494044bd72c41
noncomputable def c873tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537348389) c873tlrl c873tlrr
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387843613) c873tll c873tlr
noncomputable def c873trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2260fbbd2b88980e8f4ae82603a3d2b80023eef4ae2260f5bd2ba0983d6f4ae0008000123a098000048e0008f5bd2b80020e8f4ae
noncomputable def c873trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1801d1f280065deb7ca227177adf2a09c5deb7ca001947adf2889c51eb7ca0018b7adf2889c2deb7ca8270b7adf2a09c51eb7ca
noncomputable def c873trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2239891436718) c873trll c873trlr
noncomputable def c873trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c120000e0c898006f4de826001bd3780448000383827037ddf2889800037d2827001d1f280060df77ca227037ddf2a09800037d2
noncomputable def c873trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c1237de0fc044807483f4c1201d20fc0448df783f4c1347ae0fc044ddeb83f0112b7ae0fd304adeb83f011347ae0fd304ddeb83f
noncomputable def c873trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1306878031935) c873trrl c873trrr
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591632222154) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1306944023617) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x37dc03a3eef1d1ef5bc037ddeba3d6b7ac0018000), (unpackWindows 6 3 5 0x209811304c1202240020000), c873t⟩
theorem c873tlll_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tlll.values = true := by
  decide +kernel
theorem c873tllr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tllr.values = true := by
  decide +kernel
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18403096032) c873tlll c873tllr (by decide +kernel) c873tlll_closed c873tllr_closed
theorem c873tlrl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tlrl.values = true := by
  decide +kernel
theorem c873tlrr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tlrr.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537348389) c873tlrl c873tlrr (by decide +kernel) c873tlrl_closed c873tlrr_closed
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387843613) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trll_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trll.values = true := by
  decide +kernel
theorem c873trlr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trlr.values = true := by
  decide +kernel
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2239891436718) c873trll c873trlr (by decide +kernel) c873trll_closed c873trlr_closed
theorem c873trrl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trrl.values = true := by
  decide +kernel
theorem c873trrr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trrr.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1306878031935) c873trrl c873trrr (by decide +kernel) c873trrl_closed c873trrr_closed
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591632222154) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1306944023617) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 9711417217
noncomputable def c874tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0003c0f0f0033c0f330000c0f0303f0c0ff30
noncomputable def c874tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0d000340c0d00c3400c13ffc000010300403c1
noncomputable def c874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c874tll c874tlr
noncomputable def c874trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3e00cc80f32000f800320f33433cd0ff340c32
noncomputable def c874trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0c03c3c0f0cc3c3333033f830330f0cc3f33
noncomputable def c874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c874trl c874trr
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c874t⟩
theorem c874tll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tll.values = true := by
  decide +kernel
theorem c874tlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlr.values = true := by
  decide +kernel
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c874tll c874tlr (by decide +kernel) c874tll_closed c874tlr_closed
theorem c874trl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trl.values = true := by
  decide +kernel
theorem c874trr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trr.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c874trl c874trr (by decide +kernel) c874trl_closed c874trr_closed
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 10991417217
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0d0c33403c10300400c100c34fcf03cfc0f0f0000c0f030033c0fff0
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c3f330c0cc33330c03c0c3e003f80f320ff340332000f80cfe
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 12271417217
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f3f0033c0ff303c3c0fcf03ccc0fc300ccc0f030000c030300f0c03f30
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd0ff340ccd0033430cd0f3340fc100c3400c103004030100f040f0d
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc330f0cc003300ff80ffe0c0cc0c3e003f80cf203cc800f2000f80cfe
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c30cf03c3c3f0f0f33c3c0f00c3c300f0fccc000f0303c330f
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 14831417217
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc340f0d0300400c100f04fcf03cfc0f0f0000c0f030033c0fff0
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc0cfe0c0cc303f03cc8003e0cf343fcd00cc800fe
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
