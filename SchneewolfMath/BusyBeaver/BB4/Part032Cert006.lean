import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part032
noncomputable def c823M : Machine 4 := unpackMachine4 821459587
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c337f0cd30037c00d0c3340001c0004c0fc0000000fcf03f0f001
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc03f30cfcf33f3cc0f83033300cbc0320c0fb3033
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 821491587
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df007f01f3040fc000003c0cf0001
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3303ccf3e333403230f8c33
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 821499587
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc3f33cf803230f8c330c37f01f30400100000fcf004ccd
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 821507587
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc333ccc33e00c8c3e3cfbcc10c07f01000400003000fcf004ccd
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 821571587
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330fccffd00c8c3e0007c0100000fc0ff0cfd
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 821579587
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c0100000fc00043c1
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fccc3efff40320cc8c33
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 821587587
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10c07f01f30400100003c003f3c01
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc333cccf3e3ff403230f83fe
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 824651267
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03230fbc01000000c00040cd
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 824651287
noncomputable def c831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3007c01cc30001c00400cc0333000003000c30030c
noncomputable def c831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd3c37f0d0337cc130370c1fc040c13307c0d
noncomputable def c831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c831tll c831tlr
noncomputable def c831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3efcc803ec0f8332ccc8c3200cb032f0c8f32
noncomputable def c831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33ccff3303ccc33f0cff3eccf8f3e00cc333
noncomputable def c831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c831trl c831trr
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c831t⟩
theorem c831tll_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tll.values = true := by
  decide +kernel
theorem c831tlr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tlr.values = true := by
  decide +kernel
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c831tll c831tlr (by decide +kernel) c831tll_closed c831tlr_closed
theorem c831trl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831trl.values = true := by
  decide +kernel
theorem c831trr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831trr.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c831trl c831trr (by decide +kernel) c831trl_closed c831trr_closed
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 824651467
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0040cdc334001000003cc0f3001
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cfc3200cb03230c8c3e
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 824651487
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03230fbc01000003c00040cd
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 824667207
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32f00cbf00d00337c0cd00307c0c10000000013c004f00d
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc3033cc0cc30f3c00f8303e3cccbf332000fb303e
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 2) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 2104675207
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e30cc0cd0000001f004032
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 14904675207
noncomputable def c836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3307cc10304f01fc070c13004001c004f000000c003303c01
noncomputable def c836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c32f3370cd3334032fc3730d3c37c0dc034c0d0c340cd
noncomputable def c836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c836tll c836tlr
noncomputable def c836trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0333cf833eccfbf3e30f803ec0f8f320ccb332fccbc3e
noncomputable def c836trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f33cfcf3c0fff3303cf333f0cc3333ccf0f3
noncomputable def c836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c836trl c836trr
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c836t⟩
theorem c836tll_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tll.values = true := by
  decide +kernel
theorem c836tlr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tlr.values = true := by
  decide +kernel
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c836tll c836tlr (by decide +kernel) c836tll_closed c836tlr_closed
theorem c836trl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836trl.values = true := by
  decide +kernel
theorem c836trr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836trr.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c836trl c836trr (by decide +kernel) c836trl_closed c836trr_closed
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 824691207
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccf3300c8c3e3cfbf01f3040010000300f0040cd
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 824731267
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040fdc3f40010000c0cf033001
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cfc3200cb03230c8c3e
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 824731287
noncomputable def c839tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3007c01fc30001c004c0cf033f000003c00f300f0c
noncomputable def c839tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd3cf7f3d03f7cc130f70c1fc040c13307c3d
noncomputable def c839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c839tll c839tlr
noncomputable def c839trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3efcc803ec0f8332ccc8c3200cb032f0c8f32
noncomputable def c839trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33ccff33c3ccc33f0cff3eccf8f3ec0cf333
noncomputable def c839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c839trl c839trr
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c839t⟩
theorem c839tll_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tll.values = true := by
  decide +kernel
theorem c839tlr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tlr.values = true := by
  decide +kernel
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c839tll c839tlr (by decide +kernel) c839tll_closed c839tlr_closed
theorem c839trl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839trl.values = true := by
  decide +kernel
theorem c839trr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839trr.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c839trl c839trr (by decide +kernel) c839trl_closed c839trr_closed
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 824731467
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3330f8032f0cbc3e33f7c0103f7c3c0000c3c0007cfd
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 824731487
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc3ef3f4032f0fbc0103f7c3c0000c3c0004cfd
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 824747207
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3300c8c3ef00400000040fd
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 2104755207
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd3007c01000300000040c1
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3303fc3e0cc803e30f8c33
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 14904755207
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330ffc3e00c8c3e30cccfdf0f40fdf004000f00000130f7cfd
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 824771207
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf3330f80fd00c8f3ef304301fc0400100003c0f007fc1
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 8504795207
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7cc1ff07c0100003000007f01
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf330fccf3e3ff403230f8c33
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 21304795207
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdfc07cc1ff07c0100003c00004301
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf330fccf3e3ff403230f8c33
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 2107843227
noncomputable def c848tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x43cccf300cc000000cc0330cc
noncomputable def c848tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8c32f004032c0cbc32
noncomputable def c848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c848tll c848tlr
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc33fff8c33333f3fef3f83fec3f8c3ef0f80fe33f8ffe
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c848t⟩
theorem c848tll_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tll.values = true := by
  decide +kernel
theorem c848tlr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tlr.values = true := by
  decide +kernel
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c848tll c848tlr (by decide +kernel) c848tll_closed c848tlr_closed
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 2107843247
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcb33f2300cbc03200fcb00013c007c00c00000c00c000040032
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c3033cc0cc30cf003f8c0fefcfc8303ecc0fbc0fe
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 2107843267
noncomputable def c850tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0013007c01c3333cc0003000c030001
noncomputable def c850tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230cbc3203c8cf2
noncomputable def c850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c850tll c850tlr
noncomputable def c850trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfef3f83fef0f80fe00fb03e30fb0fe
noncomputable def c850trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ffff8c33f0cfc0f
noncomputable def c850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c850trl c850trr
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c850t⟩
theorem c850tll_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tll.values = true := by
  decide +kernel
theorem c850tlr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tlr.values = true := by
  decide +kernel
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c850tll c850tlr (by decide +kernel) c850tll_closed c850tlr_closed
theorem c850trl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850trl.values = true := by
  decide +kernel
theorem c850trr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850trr.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c850trl c850trr (by decide +kernel) c850trl_closed c850trr_closed
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 2107843287
noncomputable def c851tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3007c01cf30001c0040ccc33000c0003000c0303cc
noncomputable def c851tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbcf20fcb3f203cb0f2c0c8c32f0c8cf2
noncomputable def c851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c851tll c851tlr
noncomputable def c851trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefffbcfe0ffb3fe03fb0fec0f8c3ef0f8cfe
noncomputable def c851trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf303fc0f30cfc33003c0cf
noncomputable def c851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c851trl c851trr
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c851t⟩
theorem c851tll_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tll.values = true := by
  decide +kernel
theorem c851tlr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tlr.values = true := by
  decide +kernel
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c851tll c851tlr (by decide +kernel) c851tll_closed c851tlr_closed
theorem c851trl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851trl.values = true := by
  decide +kernel
theorem c851trr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851trr.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c851trl c851trr (by decide +kernel) c851trl_closed c851trr_closed
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 2107843347
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf30ccc0f30f83f200f80fe00c8c01f00700c000300000040f2
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 2107843387
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc3e03f8c33f004032000300c00043f2
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 2107843447
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf0c0ccf00f0c0f803f2300f800fe000cb30013c004c03c00003c0000000430f2
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 2107843467
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff2f0cb03230c83f2f004001c0070fc000303ccff0032
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff0cfffe30ccccfcffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 2107843487
noncomputable def c856tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0013007c01c3f33fc0003000c0f0001
noncomputable def c856tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230cbc3203c8cf2
noncomputable def c856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c856tll c856tlr
noncomputable def c856trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfef3f83fef0f80fe00fb03e30fb0fe
noncomputable def c856trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ffff8c33f0cfc0f
noncomputable def c856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c856trl c856trr
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c856t⟩
theorem c856tll_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tll.values = true := by
  decide +kernel
theorem c856tlr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tlr.values = true := by
  decide +kernel
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c856tll c856tlr (by decide +kernel) c856tll_closed c856tlr_closed
theorem c856trl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856trl.values = true := by
  decide +kernel
theorem c856trr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856trr.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c856trl c856trr (by decide +kernel) c856trl_closed c856trr_closed
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 2107843547
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f304f013007c01fc0703cccf33000003000c300001
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cccf30ccf33303c33e3cf803e03c83f230f80fe
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 2107843567
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff20fc8ff233c803203cbcf230073fc000703c0003000c3f3c01
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 3387891207
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccccf0fc8c3e03f800dc0340010000c00f004032
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 3387931207
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c33c03f20c0f800fe3c004c03d000033000000040032
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 2) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 3387971207
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d0c07f01f30400100000c03303c01
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03f8c333cccc3eccf40320fc8f3e
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 4667843207
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbff2c0fb3f2f3c83f23fcbc32c0c8c32f004000000700100c8cf2
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33f0ccccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 5947843207
noncomputable def c863tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb03230cbc323007c010000001c004032
noncomputable def c863tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e30fbc3e3fcbff2f3c83f2cfc803e
noncomputable def c863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c863tll c863tlr
noncomputable def c863trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33003c033c0ccc33cff8ffe33fbcfe0ffbffe
noncomputable def c863trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf303fc0f033fccf
noncomputable def c863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c863trl c863trr
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tll_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tll.values = true := by
  decide +kernel
theorem c863tlr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tlr.values = true := by
  decide +kernel
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c863tll c863tlr (by decide +kernel) c863tll_closed c863tlr_closed
theorem c863trl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863trl.values = true := by
  decide +kernel
theorem c863trr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863trr.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c863trl c863trr (by decide +kernel) c863trl_closed c863trr_closed
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 8507843227
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc333cccf3e0fc8c3e03fbcc10c07f010004000030030cf004032
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 8507843267
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333c0fe0fc8c3e30cfc0100c830c000000c00040f2
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 8507843327
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cccccf03f8c3e3cf8c3300cbf01f304001000030cf0043f2
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 8507843347
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cccccf03f8c3e3cf8c3300cbf01f304001000030cf0043f2
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 8507843367
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cccccf03f8c3e3cf8c3300cbf01f304001000030cf0043f2
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 8507843387
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3203c8f01fc07cc10004c01000000c0c33c01
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cf33303cf0f03f803300f8c3e3cf8c33
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 8507843467
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff20fc8ff233c8032f0cbcf20004f3cfcf3c3c0000c3c0cf3c01
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc33f03fccffff83fe3ff8cfef0f80fef3f8c33
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 8507843527
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc333cccf3e0fc8c3e03fbcc10c07f010004000030033cf004032
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 9787851207
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc333cccf3e0fc8c3e03f830dfc07cc1f00400003000010c04032
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 9787891207
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cccccf03f8c3e3cf8c3300cbcc10c37c010000001fc043f2
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 9787971207
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc333cccf3e0fc8c3e03f833dfc07cc1f00400003000010c04032
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 14907843227
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fc03f20c0f800fe00004f00100003c0003c0300032
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 14907843267
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f2000cbc03200fc8000100000f00cfc030f001
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ff30330c3ffc0fe0c0fb303e003f83033
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 14907843327
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccff0fc8c3e03f8001f004c0c000000cf030032
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 14907843367
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03f8c33f0040320003c0c00043f2
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 14907843467
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8032f0c83f2fff00010003c3cf3f3c01
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc33f0cccff0ff8ffe03f8cfef3fbffe
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 14907843487
noncomputable def c880tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1da0001026719aeeb8dc9c5a0000804000000220101e64aae37271992ab8dc0000000040271980048d401e60022350079aeeb8dc
noncomputable def c880tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c66025571a3388004ab6000e0022ad807980955c6000155dde780005d7779e00008abce080002eef38200000455e78f388004ab6
noncomputable def c880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 279426) c880tll c880tlr
noncomputable def c880trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ce20001a4c003aeebbce3ce2bbaef3a338aeebbce000e4aaef38f3892abbce9c6755dd718079dd775c69c6775dd71a33892abbce
noncomputable def c880trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf75de6fe338dd779af000e04566fc003d5779bf3ce355de6be338d5779af3ce20001a8cf3880959af8ce202566bcf38dd779af
noncomputable def c880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533971) c880trl c880trr
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32704525766) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2ebbd577022a025577592ab001000100010000), (unpackWindows 6 3 5 0x271980f38ce279c40038000), c880t⟩
theorem c880tll_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tll.values = true := by
  decide +kernel
theorem c880tlr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tlr.values = true := by
  decide +kernel
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 279426) c880tll c880tlr (by decide +kernel) c880tll_closed c880tlr_closed
theorem c880trl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880trl.values = true := by
  decide +kernel
theorem c880trr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880trr.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533971) c880trl c880trr (by decide +kernel) c880trl_closed c880trr_closed
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32704525766) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 14907843527
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0043013ff3ffc0004cfcf3f3c3c00003c0fcf03fc
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0fe30ccf330fc8c3ef307fc100c8f3e
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 14907843567
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3333fc3fe03f8cfe3ff83f2f004032fff0000f0f3cfc0004c3e
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 14907843587
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03f8c33f0040320003c3c00043f2
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 16187851207
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fc03f20c0f800fe3c004f00d00003c000000040032
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 16187931207
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fc03f20c0f800fe3c004f03d00003f000000040032
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 17467843207
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3333fcffef3f83fefff80fe30fbc3e00c80000007c010fc8cfe
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 18747843207
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc3e03f8cfe00c83f20000001f004c3e
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc333ffbffe30cfc3f
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 21307843227
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccff0fc8c3e03f8001f0040cc000000c0f30032
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 21307843287
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbf01f307fc10007c0100003c00f30301
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3330f8f3e03f8f33
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 21307843327
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff07f01f30400100003000f33c01
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3333fc0fe0fc8c3e3cf8c33
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 21307843347
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff07f01f307c0100003cc0004301
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3333fc0fe0fc8c3e3cf8c33
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 21307843387
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc80f2f304fc1ff07c01fc043cc00000cc0004cc1
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcf3330fcf3f03f8c3330f833e3cf8333
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 21307843527
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10c07f01f30400100003c00ff3c01
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3333fc0fe0fc8c3e3cf8c33
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 22587891207
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf37cc1ff07c0100003000007f01
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3333fc0fe0fc8c3e3cf8c33
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 22587971207
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdfc07cc1ff07c0100003c00004301
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3333fc0fe0fc8c3e3cf8c33
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 2111043227
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e30cfc01000000c0004032
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 2111043247
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e30cfc01000000c0004032
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 2111043267
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e30cfc01000000c0004032
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 2111043327
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e30cfc01000000c0004032
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 2111043347
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e30cfc01000000c0004032
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 2111043367
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e30cfc01000000c0004032
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 2111043467
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f004032c0c8001000003cc0f3001
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fc3330fbc3e30cc0cf
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 2111043487
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e30cfc01000003c0004032
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 2111043527
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ccf3330fbcc100c8f3e0c04001f00403c00000c00cf3f01
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 3391091207
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e30cc00d0000001f004032
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 3391171207
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ccf3330f833d00c8f3ef304301fc0400100000c0f00403d
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 8511043207
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0cf30f8f3e30cff01f3040010000300f004032
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 9791043207
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0cf30f8f3e30cff01f307c0100000010c04032
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 11071051207
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d3037f01f307c0df00400130073000003000c300f01
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33ccf3303cc0cffcf833e3cf8c3e0cc803ef0f8c33
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 11071131207
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d00cbc3df304c3d3cf4001f007f000003c00f303f01
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf03cccf3033ff3e30cc33e30fbc3e3cf8f33
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 12351051207
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c013c07f01c3000010003000cc00c01
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033cc330cccf3330f833e3c3403200f8f3e
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 12351131207
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7f013307cc1f3000010003c00fc03c01
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cccf3303ccf3e00c8c3e0cf8c33
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 14911043247
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3330fbc3ef0ccc32f00403200040003033c0cc007c32
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 14911043267
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f004032c0c80010000c0cf033001
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffc3330fbc3e30cc0ff
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 14911043327
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c8c3e30cc001000000c3033c01
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 14911043447
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e30cfc010000c3c0004032
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 14911043467
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cfc3e30cc0fff0cbc0100cbc3c0000c3c0004c3e
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 14911043487
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33f0f8c3303ffc0100cbc3c0000c3c0004c3e
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 14911043527
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001f004f3c00003c030f00fc
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc333cccc3ef307fc100c8f3e
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 14911043587
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e30cfc010000c3c0004032
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 17471043207
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f8c33f0040000004032
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 18751043207
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03fcc3ef0fbc01000000100c8c33
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 21311043207
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0ff3cf803230f8c33f304301fc0400100003c0f007fc1
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 1026275247
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccc0f330cc03200cc33300340010c043c000000c0033030d
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 1055139247
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc03330cc00e0cf40320c38cc10c04f01000400003000cc300403d
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 1087139247
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33043013c0400100003c00330c01
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc03e00f433d00c833e
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 6146387247
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc803d0cf40cc0000cc03f00001
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303cf33c0ccc33cccf0f3
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 1039043267
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccc0f330cc30e00cc33300c80010c043c000000c0033000e
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 1061475267
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04fc003300010300cc00000c003c003c0
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3333ccc0f30cf80330c3403200f8c33
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 1061515267
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc03330cc03e0c340320cf8301033000103000003000f00330000d
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 1061571267
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330cf8c3300c803d0cf403e0004cc00330f000000c000300301
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 1061579267
noncomputable def c932tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ccc0330c0cc00f33300c0000030000c03000cc
noncomputable def c932tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf700c13030700010cf3333cc0000400c1
noncomputable def c932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c932tll c932tlr
noncomputable def c932trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e30cc83332cccc80332000cb0032300cb0332
noncomputable def c932trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cc30f3cc3cc3033003fb00fe303fb3033
noncomputable def c932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c932trl c932trr
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c932t⟩
theorem c932tll_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tll.values = true := by
  decide +kernel
theorem c932tlr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tlr.values = true := by
  decide +kernel
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c932tll c932tlr (by decide +kernel) c932tll_closed c932tlr_closed
theorem c932trl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932trl.values = true := by
  decide +kernel
theorem c932trr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932trr.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c932trl c932trr (by decide +kernel) c932trl_closed c932trr_closed
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 2) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 1061595267
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4fc00330cc00000c003c003c0
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc03e00f433d00c833e
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 15106275287
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04fc003300010300cc00000c003c003c0
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f30fcc03f30cc3330c3403200ccf33
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 15106315287
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3300fc0330c3403230cc301033000103000003000f00330000d
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 15106371287
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3ccc03f00c803d0cf4c330004cc00330f000000c000300301
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 15106379287
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3304003d0000400cc00f3000c10cc303fc00c03030c00000030000cf003f0c
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff33fcc3cf330fcc003f0c3cc3033303cc033203cf40032300ccccf3
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 2) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 15106395287
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4fc00330cc00000c003c003c0
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fcc3300f433d00c8f33
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 16399043287
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f043013c04cc1033000100000c00f00c01
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f30fcc03f30cc333003830e00ccf33
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 16415043287
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3300fc033003830e30cccc10c04f01000400003000cc3004032
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 16437443287
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3ccc03f0cf803200f8c333c04c010c040cc00000c00004cc1
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 16447043287
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33043013c0400100003c00330c01
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fcc3300c803e0cf8f33
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 1055051427
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c03f30c0f300c3ccc03f000003000f0000c0
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc00e00ccc333034f0d30043013c04032
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 1087051427
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0f3c0f033c0ff03f00c303c000003000cc03cc0
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303cc03200f8c333c04c0d0004c010c04f0d
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 1026275427
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0001ff00c3c3cf3cc00f03f000003c003300fc0
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f33ccc0f3c3cf03330ccf0d303430d00cb333
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 1026291427
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230cc0010034c0d00f0c3c0000c00f0000fc
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 1026299427
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330034c0d00c80fc0003c0030f0001
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 1055107427
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf00c00003c00fc03cc0
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc03330cc0320c04c0d3c3400e
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 1087107427
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff00c3c3cf3cc00003c00fc003c0
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc0320c04c0d3c3403e
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 2306315427
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303403230cc0fc0003c0030f0001
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 3586315427
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303403230cc0fc0003c0030f0001
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 4866315427
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303403230cc0fc0003c0030f0001
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 6146315427
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x130f0f3c03f00c00003c00fc03cc0
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3333ccc0333034f0d00c8c33
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 8706315427
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303403230cc0fc0003c0030f0001
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 9986315427
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303403230cc0fc0003c0030f0001
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 11266315427
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303403230cc0fc0003c0030f0001
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 12546315427
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf00c00003c00fc03cc0
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc333ccc0320c04c0d3c34033
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 15106315427
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc030f0f3c3c03f000000c00f0000c0
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00ccc333cccf0d0c0400d3034032
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 17666315427
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d33f3cfc0007c3c0003c0030f00fc
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc3300c8c32f0cbc33
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 18946315427
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303403230cc0fc0003c0030f0001
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 21506315427
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc333cccf0d0c04c0d00c80fc30f0f3c0300000f003f00f300001
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 22786315427
noncomputable def c962tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f00c00003c00fc03cc0
noncomputable def c962tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340c1303400103f0cfc0ff0301
noncomputable def c962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c962tll c962tlr
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f33cc03ff0fc3330cc8c33f337f0d0334ccd00c8f33
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c962t⟩
theorem c962tll_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tll.values = true := by
  decide +kernel
theorem c962tlr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tlr.values = true := by
  decide +kernel
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c962tll c962tlr (by decide +kernel) c962tll_closed c962tlr_closed
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 25346315427
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff00c3c3cf3cc00003c00fc003c0
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3303cc0320c04c0d3c34c33
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 1026371427
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3d00c80fc0003c0030f0001
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 1026379427
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x43c10ff0ffcfff00fc33f0c3c0003c00f0f3cfc
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff300c833230cc3fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 1035987427
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03f00010003c0030f0c3d
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 1045587427
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330338c333cf400130f40323cf3cc030f03000003c00fc000fc
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 1048787427
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330338c333cf430130f403203f0c3c3cf3f000003c00f300001
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 1051987427
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3d0ff00fc33f00013cf0c3cf0f3f000003c00f303f3c
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccccf3f3380ce3338c333c3bc0e0c3800e00c8332303bf0e
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 1055187427
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf00c00003c00fc03cc0
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccc0320c04c3d3cf40ce
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 1061587427
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f403203f80fc0003c0030f0001
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 1064787427
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f403203f80fc0003c0030f0001
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 1067987427
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f3cfc0007c3c0003c0030f00fc
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333fbcfe30cfc3e00cbc3230f80fe
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 1077587427
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fc030f3cc00003c00fc003c0
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0fe30ccf3d000430130f4032
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 1080787427
noncomputable def c975tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x277aa16d8acac6ad5b62b2b1a80088ac9dea00222b2b1aa16d8ac0000b6be67235880004200000000040013b80004080000013e672f588000420
noncomputable def c975tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2201000085b48040098002bbc002685b6ef0009b56dbbc8d62b6aead2f58adabab48d62042ead2f58810bab404ee042ead013badabab4
noncomputable def c975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2712998959276) c975tll c975tlr
noncomputable def c975trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x443820000b690e0800980085dd002685b5774009b56d5dd9dea85b5716b1ab56d5c5ac6a002171677a80085c5ac6a85b571677ab56d5c5
noncomputable def c975trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xed5b5e4c13badab6d6000e0009e4c003a16d79304ee042db5a358adab6d60000b6adb3a358810b6d6bd62042db5af58adab6d6
noncomputable def c975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1095374) c975trl c975trr
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56021505) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd5b50b6adab021600200010000), (unpackWindows 7 3 5 0x9de77ad63500277ac63588000), c975t⟩
theorem c975tll_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tll.values = true := by
  decide +kernel
theorem c975tlr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tlr.values = true := by
  decide +kernel
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2712998959276) c975tll c975tlr (by decide +kernel) c975tll_closed c975tlr_closed
theorem c975trl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trl.values = true := by
  decide +kernel
theorem c975trr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trr.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1095374) c975trl c975trr (by decide +kernel) c975trl_closed c975trr_closed
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56021505) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 1087187427
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff00c3c3cf3cc00003c00fc003c0
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc333ccc0320c04c3d3cf40fe
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 2306395427
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c0cf3fc00f00fc000f3f003303c000000c003c03cc0
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf00c8c333cccc3d0cf430103f000100f4f3d
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 3586395427
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ccf3303ccf3d00f4c3d0cf4032
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 6146395427
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x430130f0f3c03f3cc00f03f000003c000303fc0
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f033c0f30fcc00f30cc3333cf403200ccf33
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 8706395427
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ccf333cf400130f40323cf3cc030f03000003c00fc000fc
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 9986395427
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ccf333cf430130f403203f0c3c3cf3f000003c00f300001
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 12546395427
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf00c00003c00fc03cc0
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3333ccc0320c04c3d3cf4c33
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 15106395427
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f403230cc0fc0003c0030f0001
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 16386395427
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f403230cc0fc0003c0030f0001
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 18946395427
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f3cfc0007c3c0003c0030f00fc
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f00c8c33f0cfc3f
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 21506395427
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fc030f3cc00003c00fc003c0
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc333cccf3d000430130f4032
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 22786395427
noncomputable def c987tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f3cc00003c00fc003c0
noncomputable def c987tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1fff00010c043fc03f0cfcf3f0ffc
noncomputable def c987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c987tll c987tlr
noncomputable def c987trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fff40320cc83fdf0f4f3dfcf4ffd
noncomputable def c987trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff33cc3f33fcccff
noncomputable def c987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c987trl c987trr
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c987t⟩
theorem c987tll_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tll.values = true := by
  decide +kernel
theorem c987tlr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tlr.values = true := by
  decide +kernel
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c987tll c987tlr (by decide +kernel) c987tll_closed c987tlr_closed
theorem c987trl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987trl.values = true := by
  decide +kernel
theorem c987trr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987trr.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c987trl c987trr (by decide +kernel) c987trl_closed c987trr_closed
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 25346395427
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff00c3c3cf3cc00003c00fc003c0
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf330fcc0320c04c3d3cf4c33
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 1055051447
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30040fc00040c00003000cc030c0
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc03330cc0323c04c0d3c3400e
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 1087051447
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01cf000fc00070c00003000cc003c0
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc0323c04c0d3c3403e
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 1026275447
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00043013034fc00000cc00f000fc
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf33300cb03330ccf33
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 1061587447
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe30ccc3d00c8c3e03f00010003c0030f3c01
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 1039051467
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03f00010c043c000000c03300fc0
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33c3ccc333038f0ec0cf333
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 1039075467
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200043010c34fc00000cc00f000fc
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf3333c3b03330ccf33
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 1039091467
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f33ccf0f330ccf0ec0cf33300c80010c34fc00000cc003f0c0e
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 1039099467
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f33ccf0f330ccf0ec0cf33300c80010c34fc00000cc003f0c0e
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 1039107467
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f33ccf0f330ccf0ec0cf33300c80010c34fc00000cc003f0c0e
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 1039115467
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200043010c34fc000000c033000fc
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33c3ccc333c38033c0cf333
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 1039131467
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c8c0ec0cc0010000cc003f033d
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 1039139467
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d00c83013304fc13f000fc0000cc00f00001
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f330cf3330c38f0ec0ccf33
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 1039171467
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40010c04fc000000c033000fc
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33c3ccc333038f0ec0cf333
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 1039195467
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200043010cf4fc00000cc00f000fc
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc0f3c3cf3333c3b03330ccf33
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 1061475467
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc04c0dff000fc0007cc00f03f000003c003300fc0
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f33ccc0f3c3cf03330ccc3e3c340323cfb333
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 1061571467
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03230f80010003c0003f0c3d
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 1061579467
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd03f4cfd30f40010f07c3d0ff0cfcf3f3c3c0003c0003f3ffc
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f0cccf3fffbcfe3ff8c33f0f833230f80323ff7ffdf0c8cfe
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 1061587467
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f3cfc0007c3c0003c0030f00fc
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333fbcfe30cfc3e00cbc3230f80fe
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 15163843467
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230f800100cbc3233f3cfc0003c3c03f3ffc
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc33f0cccff0ff8ffe03f8cfef3fbffe
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 2319043487
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30103f000130040c00003000cc030c0
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf33303cc3300c800e00cc333
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 2325443487
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c800e30cc001000300003f0c01
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 2328643487
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c800e30cc001000300003f0c01
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 2335043487
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30040fc00040c00003000cc030c0
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf33303c0333c040320038c33
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 2357443487
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf33303c03e3c0403230ccc0103f00010300000c003300c300301
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 2360643487
noncomputable def c1013tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff0c0fc00ff0c33c00000c000300f000fc
noncomputable def c1013tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3040cc10f30430c10c00730010030730c1
noncomputable def c1013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c1013tll c1013tlr
noncomputable def c1013trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cc3033cc0cc033e00cc8003e300f8c33e
noncomputable def c1013trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf33f30cf0f33f300f0f3cf3cf30c03c30cf
noncomputable def c1013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1013trl c1013trr
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1013t⟩
theorem c1013tll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tll.values = true := by
  decide +kernel
theorem c1013tlr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlr.values = true := by
  decide +kernel
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c1013tll c1013tlr (by decide +kernel) c1013tll_closed c1013tlr_closed
theorem c1013trl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trl.values = true := by
  decide +kernel
theorem c1013trr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trr.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1013trl c1013trr (by decide +kernel) c1013trl_closed c1013trr_closed
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 2367043487
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01cf000fc00070c00003000cc003c0
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303cc333c0403200f8f33
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 6146251487
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03f00010c043c000000c03300fc0
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303cf33c0ccc33cccf0f3
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 6146267487
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c0ccc33000430d0000cc003f0032
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 6146275487
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200043010c34fc00000cc00f000fc
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0fcf3f3303c0f330cf3333ccf0f3
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 6146291487
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fcfccc0f3cccc33cccf0f300c80010c34fc00000cc003f3033
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 6146299487
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fcfccc0f3cccc33cccf0f300c80010c34fc00000cc003f3033
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 6146307487
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fcfccc0f3cccc33cccf0f300c80010c34fc00000cc003f3033
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 6146315487
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200043010c34fc000000c033000fc
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303cf33c0ccc33cccf0f3
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 6146331487
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00cb03330cc0010000cc003f033d
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 6146347487
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f30ccc0ff3c803233cb0333cf40010cf7cc00000cc003f3f3d
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 6146371487
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40010c04fc000000c033000fc
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303cf33c0ccc33cccf0f3
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 6146387487
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f3f3303cf3330cf333c3cc0f20cf403203f00003300fc00007033
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part032
