import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c390M : Machine 4 := unpackMachine4 227733297
noncomputable def c390tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc0c30f0f0fc3c0300c00cc30330000c030303c0c0c330
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf10f3c700f1033c70cf10fc333f0c03c330f0c33c3000f1
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c390tll c390tlr
noncomputable def c390trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0f8f3cd0000b0002cc33433cd0033700cd0c33733cd
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f0f00c300f0f03c3c03f8c003cccf8f33e003f800c3
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c390t⟩
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tll.values = true := by
  decide +kernel
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trl.values = true := by
  decide +kernel
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 227893297
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc0c30f0f0fc3c0300c00cc30330000c030303c0c0c330
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf10f3c700f1033c70cf10fc333f0c03c330f0c33c3000f1
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0f8f3cd0000b0002cc33433cd0033700cd0c33733cd
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c330f0c00c3c030c03c3c03f80003cccf8f33e003f8c003
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 228213297
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc0c33f0f030cc0f0f00c033f03000cc03030000c0c0303c0c30330
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf1c33c430f1003c700f1cc3c4cf0c0fc300f0c0cc33330cc3c333f0c
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ec00f8f3cd0cf3733cdc000830cdcc33400cd0f3c73cf1c0334f0cd
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c330f0cc0c30030f00c300f0c00fec03fb333e3c0f8333e3ccf8c003
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 228373297
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c00d03c30c031003c4f0f00c030f030000c0303000cc0030c
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc300f0c333e003f8c003cc008003e0c33433cdc0008303e
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 228533297
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf100334030c03c3000f100cc0f0f0000c030303c0c0300c
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc300f0c333e003f8c0030c008003e0cf37000230008303e
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 228693297
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4030c03c3000f100cc0f0f0000c030303c0c0300c
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c00fe3000c00c3000f8303e0c33433cdc0008333e
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 229013297
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc0c30f0f0fc3c0300c00cc30330000c030303c0c0c330
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c700f1033c70cf10fc333f0c03c330f0c33c3000f1
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0fb33cd3cf3700320c33730cdcf3c400cdc033433cd
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f0f00c300f0f03c3c03f8c003cccf8f33e003f800c3
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 229173297
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0c30c33c30c00c33f0f00c033030cf0cc3033030cc0f030000c0303000cc0f0f0
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c400f1c03c70cf10c0c4ff0cffc303f0c33c33cf0ccfc33f031
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200460) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cbf032fcf3733cd3cf370032cc33700cd0c337fcf1cf3c4fcf10033433cd
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f0fc3c300f0c00c3c030f03c3c03fbf33e003fb333e0c0f8333e3ccf8c003
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200460) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 229333297
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c33c30c00c33f0f00c033030cf0cc3033030cc0f030000c0303000cc0f0f0
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c43cf1c33c700f1033c4ccf1ffc333f0c3fc33cf0cc3c30cf0c0fc3000f1
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cbf032c00c8f3cdfcf3430320cf3430cdcc33400cd3f3c7fcf1c033733cd
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f0fc3c300f0c00c3c030f03c3c03fbf33e003fb333e0c0f8333e3ccf8c003
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 229493297
noncomputable def c399tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c30c30cfc3c0300c00c33033030cc0f030000c0303000cc0f0f0
noncomputable def c399tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c40cf1c33c4ccf1cfc3000f1c3c30cf0c0fc3300f1
noncomputable def c399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c399tll c399tlr
noncomputable def c399trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0ccfb0032300c8003e0cf3733cdc033430cdcc334f3cd
noncomputable def c399trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c330f0c00c3c030c03c33000c30033ccf800fec03fb3003
noncomputable def c399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c399trl c399trr
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c399t⟩
theorem c399tll_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tll.values = true := by
  decide +kernel
theorem c399tlr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tlr.values = true := by
  decide +kernel
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c399tll c399tlr (by decide +kernel) c399tll_closed c399tlr_closed
theorem c399trl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399trl.values = true := by
  decide +kernel
theorem c399trr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399trr.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c399trl c399trr (by decide +kernel) c399trl_closed c399trr_closed
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 229813297
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f1033c433f103c33f00c00c3000f13c3c0c0f0f03c0f030000c0303000cc0300c
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c03c33000cf0fefc3fbc0030ccf8003e0c0f833cd0033430cdc00c800fe
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcf0fc300), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 229973297
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc0c30f0f0fc3c0300c00cc30330000c030303c0c0c330
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf1333c700f1303c40cf10fc333f0c03c330f0c33c3000f1
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0fb33cd3cf3700320c33730cdcf3c400cdc033433cd
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c330f0c00c3c030c03c3003fb00fe0ccfb333e3ccf8c003
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 230293297
noncomputable def c402tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc0c30f0f0fc3c0300c00cc30330000c030303c0c0c330
noncomputable def c402tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf10f3c700f1033c70cf10fc333f0c03c330f0c33c3000f1
noncomputable def c402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c402tll c402tlr
noncomputable def c402trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003e0c0f8f3cdc00c8003ecc33433cd0033700cd0c33733cd
noncomputable def c402trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c330f0f00c33030c03c3c03f8c003cccf8f33e003f800c3
noncomputable def c402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c402trl c402trr
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c402t⟩
theorem c402tll_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tll.values = true := by
  decide +kernel
theorem c402tlr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tlr.values = true := by
  decide +kernel
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c402tll c402tlr (by decide +kernel) c402tll_closed c402tlr_closed
theorem c402trl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402trl.values = true := by
  decide +kernel
theorem c402trr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402trr.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c402trl c402trr (by decide +kernel) c402trl_closed c402trr_closed
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 419253297
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c330f8ccd3f34f3e0c33cf0ffc033000c3c30fcc00f1
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 483413297
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc7f310cc4031c0c73313c3030ccc33c3000c3030c033f0c
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30fc3ef308c3e000fccd300bcf1c3c4cf13334cc2
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 483573297
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c700dffc030c0cc4f30fcc3c3000c0c300cc3cf0
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0cfc230f8f3ecf34fcd03370cd3334cc2
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 483733297
noncomputable def c406tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x117af0000d3280000288da0c000000003288140000235ca20525a87000003000000000000c0001470000030036a1c00000c0000002a368300
noncomputable def c406tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x117af0034d398a9d9534e68de0da9d0032ac8c36a7668e8b230da910d39a3780051e3a235da0036a2a33a07400daa68ce81d0da914d39a378
noncomputable def c406tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1404666697576) c406tlll c406tllr
noncomputable def c406tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x8da0c501a9d9400ca8ea0000d9a3a23a8000000003140657af4d34d39845ebc34d34e6257af0d34d39845ebd34d34e60000d0032a3a8
noncomputable def c406tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x23a2368d400008d750d210000032a368d40005a235ca1d00da800032875d96a0000ca1d00014a8d72874000000350d21
noncomputable def c406tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474888221) c406tlrl c406tlrr
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 659359087776664) c406tll c406tlr
noncomputable def c406trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d95e0d34e6bd36a7668d896c6a45e0034e6bda917834d39af4da9d4e68ce9500da8a8d84604036a9a36118136a7432a33a54da9d003525b1
noncomputable def c406trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xa9d940003a9480005a236870e000340003a949d96a0000070e7657934d39af400050000070e00da800001c3800052a36870e
noncomputable def c406trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 743674882614973) c406trll c406trlr
noncomputable def c406trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d95e0d39af8ea9d9539a3798aa45e0032af8ea917834e6be38da910ca8de620003688d7a948036a0ca8dd5e00daa3a237578da914e68de62
noncomputable def c406trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xa9db139a3628cdaa00ca8d83b36a8139a360ec00082a35d42b7657934e6be3800080000d42ba9db0000350ac0008a235d42b
noncomputable def c406trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 743674882928526) c406trrl c406trrr
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 56542751314) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3755116914757) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x9a3a134e60d39a3a234e68c32a3a2368a8daa235ca8d74d34c34d30034c00ca0000c0000), (unpackWindows 10 3 6 0x765a8036aa9d95d95ea9178da9d36a44000d000140000), c406t⟩
theorem c406tlll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlll.values = true := by
  decide +kernel
theorem c406tllr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tllr.values = true := by
  decide +kernel
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1404666697576) c406tlll c406tllr (by decide +kernel) c406tlll_closed c406tllr_closed
theorem c406tlrl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlrl.values = true := by
  decide +kernel
theorem c406tlrr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlrr.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474888221) c406tlrl c406tlrr (by decide +kernel) c406tlrl_closed c406tlrr_closed
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 659359087776664) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trll.values = true := by
  decide +kernel
theorem c406trlr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trlr.values = true := by
  decide +kernel
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 743674882614973) c406trll c406trlr (by decide +kernel) c406trll_closed c406trlr_closed
theorem c406trrl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trrl.values = true := by
  decide +kernel
theorem c406trrr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trrr.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 743674882928526) c406trrl c406trrr (by decide +kernel) c406trrl_closed c406trrr_closed
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 56542751314) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3755116914757) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 484213297
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33334cc230f833100c3c300c300f1
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 484373297
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c430c0cc7cf000c3c30fcc3ff0
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf3e030cfc23334fcd3308c3e
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 484533297
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ff0ffc030cfcc0cf000c3c300cc3cf0
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c33e3cf80c33308fc233343cd3f34c3e
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 485013297
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c31f0c43310c30f0c00c3c30f033f0c
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cc3ec00c0c3f0c8cf203c4ccdf337cf2
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 485173297
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3313cc7f0c30c7c31f03030c00c3c303030f0c
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30fcf230fb003f337c3203c7c0d3334cf2
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 485333297
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc43313cc4f0c00c3c300c33f0c
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30fc3e030fcf23337ccd33c8c3e
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 485973297
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc030c0cc7f3000c3c300cc3cf0
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf3e030cff20f34fcd33c8c3e
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 547413297
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7f0c03c7cf10c330f0f033c3000c303003c0f0c
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3f3fbc3e33fb003fc083023c08c023337ccdf008c3e
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 547573297
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30230f80f100c3c300c30ccd
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 547733297
noncomputable def c416tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0c03c330f0cc0c30300c00c30c30c3c3c3033030cc0f030000c0303000cc3f0f0
noncomputable def c416tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3cd0cf3733cd0c33400cdc033730cd0f3c70cf1333c700f1cfc3000f1033c73cf1
noncomputable def c416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c416tll c416tlr
noncomputable def c416trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c20030b00c20fc0b0f0233c0b3f0230c080302c0c083002c0008c002cc0080f02
noncomputable def c416trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f0cc3c3c030cc0030030c03c3003fb333e3ccf8303e30f08003e0ccfb00fe
noncomputable def c416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c416trl c416trr
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c416t⟩
theorem c416tll_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tll.values = true := by
  decide +kernel
theorem c416tlr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tlr.values = true := by
  decide +kernel
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c416tll c416tlr (by decide +kernel) c416tll_closed c416tlr_closed
theorem c416trl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trl.values = true := by
  decide +kernel
theorem c416trr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trr.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c416trl c416trr (by decide +kernel) c416trl_closed c416trr_closed
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 547893297
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30230f80f100c3c300c30ccd
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 548213297
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c330f8fcd0c08f3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 548373297
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0c3003103c7cf000c3c30fcc3ff0
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf3e030cf023f34c020c08c3e
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 548533297
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33cf80c30c08fcd0008c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 548693297
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c003030cc3e00083023cf8ccd0c300f1f3c0030f0c3f30ffc0fcd
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 549013297
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf3e030c33233343cd3f34c3e
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 549173297
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4f0c00c3c300c33f0c
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30fc3e030ff32f3343323cc8c3e
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 549333297
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334f0c00c3c300c33f0c
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30fc3e030fcf23ccbf3233c8c3e
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 549493297
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc030cfcc0cf000c3c300cc3cf0
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c0c3330c3c330f833e0f34fcd0cc8f3e
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 549973297
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c330f8fcd0cc8f3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 550133297
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf3e030c3f20cc80f230f8ccd0c300f1f3c0030f0c3f30ffc0fcd
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 550293297
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c330f8fcd0cc8f3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 611253297
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30c0c0c33cf8fcd30f800303c7ff00c33f3000c3c30f3c0ccd
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 3299253297
noncomputable def c430tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x18b1b0033912000000e46854c0000000348c140000119de3050031b003391206172c00000c00031b0000080c0000000000c01b207000003000052c00000c018b1b0000080c
noncomputable def c430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x31b2000033875ba98391a25b00000000031404000046854501a9c6c3391aa7001630ce467a031ba919de7211c6ea46779c8400c6c3391aa72a8630ce467a0
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 486636977957980) c430tll c430tlr
noncomputable def c430trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1400002c3aa62c0ce4686d00014e4677a35baa13919de8d31ba91a258585c6ea4689616100014000348b6a6170000d22d6ea6000035ce4000c0ce4686d
noncomputable def c430trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x6ea70e4676dec000c0000db4ba98b000036d2c000c3919db7bb1b2000001c0cc6ea0033984700014e4688d59baa1391a239631b2000001c0dc6ea00339847
noncomputable def c430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 745567667882766) c430trl c430trr
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 781512249232925) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x391a0e4670ce4400ce0000c0000), (unpackWindows 15 3 6 0x2a62c71ba8c6ea6ea85ba9c62c6ea71b00c6dba98a985c000cb1b20c6c8000140000), c430t⟩
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tll.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlr.values = true := by
  decide +kernel
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 486636977957980) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430trl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trl.values = true := by
  decide +kernel
theorem c430trr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trr.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 745567667882766) c430trl c430trr (by decide +kernel) c430trl_closed c430trr_closed
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 781512249232925) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 16099253297
noncomputable def c431tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd3e78814436170000040c0000000078814436ab00000180000000000018085d0700000180000ab00000180002170000040c
noncomputable def c431tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x85d0d7f1fa7c085d0d1e9fa7c0000007f1fa7c0436177e9fc7a0002170007a7a0436170007a7a0002177e9fc7a0000001e9fa7c0
noncomputable def c431tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3823601684) c431tlll c431tllr
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x500003c2d042e800003d1d6c2e800003d1d00000d3f4f281436abd3f8f9e8000000000328100000e3f4f281436ab00f4f9e885d0de3e78854000ab00f4f9e885d0d000788544361700f4f44c00217d3f8f44c43617d3f8f44c85d0dd3e78854000abd3f8f9e8
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2297823556684) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x50000058e85d0dd3f4faf185d0de3f4faf1ba1b0d3f8fd5dba1b000f4fd5d00010d3f8fd5d85d0d00003ae96c2e8e3f4fe356c2e8d3f4fe35042e8e3f4fe35ba1b57f1f3c2d000051e9f3c2dba1b51e9f3c2d000057f1f3c2d042e8d3f4fe350001000f4fd5d
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xba1b07f1f3be3ba1b01e9f3be3000107f1f3be3ba1b000003be36c2e87e9fc6bf0001000003be3000101e9f3be36c2e80007a6bf6c2e800000383042e80007a6bfba1b57f1fa5be000051e9fa5beba1b51e9fa5be000057f1fa5be042e800000383042e87e9fc6bf
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3274023504971150) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3274023504985133) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x7e9fc7f1fa1e9fa0007a7f1f31e9f3d3f8fe3f4fd3f4f00f4f0000300000), (unpackWindows 10 4 5 0x4361700217ba1b5ba1b00001085d0d6c2e8042e80000500000), c431t⟩
theorem c431tlll_closed : every (GhostNGram.checkLocal c431M c431S 3) c431tlll.values = true := by
  decide +kernel
theorem c431tllr_closed : every (GhostNGram.checkLocal c431M c431S 3) c431tllr.values = true := by
  decide +kernel
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 3) c431tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3823601684) c431tlll c431tllr (by decide +kernel) c431tlll_closed c431tllr_closed
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 3) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 3) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2297823556684) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 3) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 3) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 3) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3274023504971150) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 3) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3274023504985133) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 803413297
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3103c730c3c33f0c003300c00c3030f0c030c
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc3ef0f80333337ccd33c7cf13037c02
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 803573297
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f0cfc33031c03030c00c3c30003330c
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc3e00cc0f3f334c02c3c4c0d3337c02
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 803733297
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0cfc30c31c03030c00c3c30003330c
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc3e00cc0f3000b0023034ccdf337c02
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 803893297
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0cfc30c31c03030c00c3c30003330c
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cfc023034ccdf334c3e
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 804213297
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c430ccc3300c00c3c300030c0c
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc033c0cfc02c3c4c0d3334c3e
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 804373297
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f33337c0230f8c3103c400c00c3c300c30c0d
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 804533297
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f33337c0230f8c3103c400c00c3c300c30c0d
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 805013297
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cc30f0cfc3300c00c3c30003030c
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330f803303cfccdc3c4c0d3337c32
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 805173297
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f0cfc30c31c03030c00c3c30003330c
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330f803303cfccdc3c4c0d3337c32
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 805333297
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cc30f0cfc3300c00c3c30003030c
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330f803303cfccdc3c4c0d3337c32
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 805493297
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f0cfc30c31c03030c00c3c30003330c
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033f0cc0f3f337c32c3c4c0d3334c3e
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 805973297
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f33337c3230f8c3103c400c00c3c300c30c0d
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 806133297
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3103c730c3c33f0cc033c0c00c3c30003030c
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfcfe00cf033f0c8c3e3034ccdf334cfe
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 867253297
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf33334c3e0c30030f0c00f1
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 9891253297
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3334c3e03cc0f100c3c300c3000d
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 11171253297
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10337ff0f3c0ff00c30f30fcc3c3000c0c300cc0cf0
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0fccc0f3c3c33e3cf803e0f34fcd30f80f3
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 23971253297
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337f0c03c70f10c3330c00c3c303030f0c
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf03330f80fec3f8c33
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 1123253297
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf10c30f0c00c3c30f033f0c
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfcfec0cc0f330fbc3effc4ccdf334cfe
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 1187573297
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff00c33f3000c3c300cc3cf0
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3e03cc3c233343cd3f34c3e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 1188213297
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33cf80f30f08ccd3f34c3e0c33cf0ffc033000c3c30fcc00f1
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 1188373297
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0c3033103c7cf000c3c30fcc3ff0
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3e03ccfc23f34cc20f08c3e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 1188533297
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3e03cc3c2000830230f8ccd0c300f1f3c0030f0c3f30ffc0fcd
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 1188693297
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303ccc3e03083c23cf8ccd0c300f1f3c0030f0c3f30ffc0fcd
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 1189173297
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3f230f80f100c3c300c30ccd
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 1189333297
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f13337ccd0c30f0c00c3c30f033f0c
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfcfec0cc0f330fbc3e0fc8ff2ffc8cfe
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 1190133297
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8c3e03cc0f100c3c300c30ccd
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 1190293297
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8c3e03cc0f100c3c300c30ccd
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 1251253297
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3e03cc0f100c3c300c30ccd
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 99893357
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c7fc310f0c7c031030c73c31f0c30030c30c30f030000c30030c0030c031
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030f303efcc08303e3000f30020cc0830cd303c7c0f1cc334f302
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 163893357
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c430f10cc33f33000c300c31ff0c0cc303f0c0f030000c0c030fc0c0f330
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030cccc30f0f8303e3c0f8fc3e3f334f0cd0f337030d030370c0d0c3343302
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
