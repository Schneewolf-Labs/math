import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part042
noncomputable def c205M : Machine 4 := unpackMachine4 1134788487
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1000c430310c3c4f00c0000030003c003f00c
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cc003ef00cc003200034300d003340332
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 8942788407
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31fc03cc000c43000000c00f000f00
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc333ccc0320034c0d3c3403e
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 10222788407
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7cc000c4c313c03f000000c00f000cc0
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c333cccf0d0034c0d0c34032
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 21742788407
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc000c7cc00f00fc03c03f000000c00f000cc0
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303fc03200f8c33303430d0cc4f310034f0d
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 53188407
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310300cc0f300f000000c00f003f00
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8f0d00c8c0d0cc4f31003430d
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 120388487
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0c0c30f0c3033cc00033c0c0300f00fc03c000000c000c00cc0
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc034c0df3c70f133c400dfcc73313cc7c31c0c4c310cc40f1
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320ccb33230c8032c0cbc3233340cdc334f0d0c3730dfc37ccd
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c30c0c003c00f3033cf833eccf8c3e00fb03ef0fbf3e
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 184388487
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4f0c3033c0cfc33f003303c000000c003c03cc0
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0df3c400dc0340f1c3c4f31f0c4331fcc4cf1
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c3200cb032f0cb0cd3337f0dcc34f0d0337ccd
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c33cfbf3ec00fc3e0cfb03efcc803e30fb33e
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 248388487
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f030f0cfc33f00f303c000000c003c00c0c
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034f0d003700d30370f133c7f31f0c4f3103c7cf1
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332ccc8032c0c8ccd03370cdf334c32
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cf3efcfb003f0f833e00fb03e30fb33e
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 312388487
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4f00cfc030300c0000030003c003300c
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c7c0f10c3c700f10c0c73031003c4c0f1
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c80032c00c8300dfc3c4000dc0037300d
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000f00033000fc03e000fb003e300f80003
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 440388487
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb0030034c0d00c803130c7c000000c0030300f1
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 504388487
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb0030034c0d00c803130c7c000000c0030300f1
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 568388487
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c3c03f000000c00f003cc0
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d33c7cf10037f3130c7c313cc40f1
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c32f0c83323337ccd3c37f0d0334032
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3fcfb003cc0c33e00f8c3ef0f8f3e
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 760388487
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4f0c3033c0cfc33f003303c000000c003c03cc0
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d003700d30370f133c7f31f0c4f3103c7cf1
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c8ccdf3340cd3c37f0dc334032
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf0f33cfbf3ec0cfc3e0cfb03efcc803e30fb33e
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 824388487
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f030f0cfc33f00f303c000000c003c00c0c
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df037cf1003700d03c70f1f0c4f31fcc4cf1
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320ccbccd00cb0cdfc340cd3337032
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccf3efcfb033f0f833e00fb03e30fb33e
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 888388487
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f030f0cfc33f00f303c000000c003c00c0c
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034f0d003700d30370f133c7f31f0c4f3103c7cf1
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332ccc8032c0c8ccd03370cdf334c32
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccf3efcfb033f0f833e00fb03e30fb33e
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 952388487
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c4f0f10c0c400f10c3c4f00cfc030f0000000030000c0300031
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff033300cfc033cc0cc003e300fb300d00034300d000cbc03e
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1080388487
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c300313f03fc03033f003303c000000c003c03cc0
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f300fb033cccc30d3c3400d3cc40f13034032
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 1144388487
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fc03000310c0c4300c0000030003c000f00c
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cc003e300cc300d3c3c7f0f1000340032
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 1208388487
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cf300c0cf030f000000c00f003f00
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0034c0df0340f100c4c313cc4cf1
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc80320334ccdf334332
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033ccccf3e30fbc3e0cfbf3e
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 7736388587
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf800f0034c0d00c803130c7c000000c0030300f1
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 20536388587
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c00c4cc0f300c0c3c03f000000c00f0000c0
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0d00c803e0034c0d0cc4f3103c430d
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 120388687
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf0f3c30f3cc0c0f3c3cfc033003c00c000003000f0030c0
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d3037cf1c3c4cf10034f31fcc4c3100c7031f0c40f1
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc8c32f0cb33200c8ccdf3340cd3c37f0dc337032
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf03300fc03fc0f33e3cfbc3ec0f8c3e0cfbf3e
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 184388687
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4f3c30f3c3cfcf3f003303c000000c003c03cc0
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0df3c400dc0340f1c3c4f31f0c7331fcc4cf1
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c3200cb032f0cb0cd3337f0dcc34f0d0337ccd
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc33cfbf3ef00fc3e0cfb03efcc803e30fb33e
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 248388687
noncomputable def c228tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f0f0f3cfcf3f00f303c000000c003c00c3c
noncomputable def c228tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034f0d003700d30370f133c7f31f0c4f3103c7cf1
noncomputable def c228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c228tll c228tlr
noncomputable def c228trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332ccc8032c0c8ccd03370cdf334c32
noncomputable def c228trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cf3efcfbc03f0f833e00fb03e30fb33e
noncomputable def c228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c228trl c228trr
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tll_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tll.values = true := by
  decide +kernel
theorem c228tlr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tlr.values = true := by
  decide +kernel
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c228tll c228tlr (by decide +kernel) c228tll_closed c228tlr_closed
theorem c228trl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228trl.values = true := by
  decide +kernel
theorem c228trr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228trr.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c228trl c228trr (by decide +kernel) c228trl_closed c228trr_closed
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 312388687
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f1f03c4f0f1003c43031cc0c700f1000c7303cfc0f0f0000000030000c0f30031
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00ff003c000fc03e0000fc003000fb0032f00cb300dc0034300d000cb003e
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fcc00), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 440388687
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc030034c0d00c803130c7c000000c0030f00f1
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 504388687
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc030034c0d00c803130c7c000000c0030f00f1
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 568388687
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3cc030f0f000000c00f003f00
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf10034f31fcf003130c40f1
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c232tll c232tlr
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0cf3ef0f833efcf803e00c83323334f0dfc340cdf334c3e
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 760388687
noncomputable def c233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3cc030f0f000000c00f003f00
noncomputable def c233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf10034f31fcf003130c40f1
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c233tll c233tlr
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccf3ef0f833efcf803e00c83323334f0dfc340cdf334c3e
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c233t⟩
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tll.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tlr.values = true := by
  decide +kernel
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 824388687
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf300c3cf0f0f000000c00f003f00
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4f3100c4c31f0c7f31
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323337ccd00cbf0d3037c0d3c340cd
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fcccf3e30fbc3e0cfbf3e
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 888388687
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c3c03f000000c00f003cc0
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d33c7cf10037f3130c7c313cc40f1
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3200cbc320cc8ccd3c37f0d0337ccd
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc33fccc33e00f8c3ef0f8f3e
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 952388687
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0cc003200034300d000f800310c0c4f0000000030000c0f000f1
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 1144388687
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f3130f0f3c00c7f00f303c000000c003c03fc0
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff30cfbc33fcccfcd00c8f0d0034c0d333403e
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 7736388787
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cfc03cc030f03000000c00f000f00
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c3403200f800d30c4f3103c4c0d
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 20536388787
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0f3c0f00fc0ff03f003303c000000c003c03cc0
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03fc30d3c3403203c400d30c43313cc4c0d
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 126788427
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403200300310000c00f000c31
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 126788447
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403200300310000c00f000c31
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 126788467
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403200300310000c00f000c31
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 126788487
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3303403200f803130c7c000000c00003000d
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 126788527
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403200300310000c00f000c31
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 126788547
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403200300310000c00f000c31
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 126788567
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403200300310000c00f000c31
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 126788587
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3303403200f803130c7c000000c00003000d
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 126788627
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403200f00310000c00f000c31
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 126788647
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403200f00310000c00f000c31
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 126788687
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f803c00c4c000003000f000c31
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 126788727
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0cc0f30003c3c03f000000c00f0000c0
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0d00c803e0034c0d30c43313cc430d
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 126788747
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c00c433c30f3c3c3cf3f00f303c000000c003c0003c
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030c332333403200f8c0d3c34cf13cc40f100340cd
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 126788767
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80c3303403203c803130c7c000000c0000f000d
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 126788787
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403200f00310000c00f000c31
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 190788407
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0d00c803e00c4c310000c00f00000d
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 254788407
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0d00c803e00c4c310000c00f00000d
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1598788407
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003cc0d00c803e00c4c310000c00f00000d
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 7998788407
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003cc0d00c803e00c4c310000c00f00000d
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 9278788407
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003cc0d00c803e00c4c310000c00f00000d
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 10558788407
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003cc0d00c803e00c4c310000c00f00000d
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 14398788407
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc0d00c803e00c4c310000c00f00000d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 20798788407
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4cc0f3000313c03f000000c00f0000c0
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc03e030c03f0c34f0d3cc400d3034032
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 446788407
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c03200f8c0d3cc400d3c34031fc03cc00c000003003c003c00c31
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 510788407
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313303cc000c4f000000c00f003f00
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03200f830d3cc400d3034f0d
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 574788527
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30cc803e3034cf1003403200c4c0cf033c000000c000030c31
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 574788547
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e030c0320034c0d0cc803130c7c000000c00f030cf1
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 574788727
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcf0f0fc0ff03f3cf303f003303c000000c003c003c0
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30cc803e3c34c0d0c340323fc4f3133c4c31fff00310cc400d
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 574788747
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c7c3cfcf00313c03f000000c00f003cc0
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c33200f833e3c34ccd33c400d3034032
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 638788407
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c7cc000c4f000000c00f003f00
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0c0320034c0d3c3403e
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 766788427
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80f30034c0d00c8c0c00c4c000003000f000c31
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 766788467
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xd0c03400310c0c730310c030f00c0000030003c003f00c
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cc00f30c3cf30f3000f8c03e000c8c032f00cbc03e
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 766788527
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80f30034c0d00c8c0c00c7c000000c000030c31
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 766788547
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc00d303403230300310000c00f000c31
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 766788567
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc00d303403230300310000c00f000c31
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 766788627
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc00d303403230f00310000c00f000c31
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 766788727
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0f3c0f00fc0ff03f003303c000000c003c03cc0
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc30d3c340323cc400d00c4c310cc4c0d
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 766788747
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c31f0f0f3cfcf3f00f303c000000c003c00c3c
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e03cc0320cc803e3c340cd33c400d3034ccd
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 766788767
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fe03cc03e303403203f8c313ff003130f00003003c0033f000d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 830788407
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c803e00c4c310000c00f00000d
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 8574788407
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31fc03cc000c43000000c00f000f00
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8f3e03cc0320034c0d3c3403e
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 9854788407
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7cc000c4c313c03f000000c00f000cc0
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e3cf80f33c340320034c0d0c3403e
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 12414788407
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc0f300f803233c8c3e3034c310037c000000c0000c7c0d
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 21374788407
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c310f00fc0ff03f003303c000000c003c03cc0
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc03e30f8f3e0c34f0d3cc400d3034032
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 2238788407
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f303403200f803130c4c000003000f00000d
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 9918788407
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303cc0d00c803e00c4c310000c00f00000d
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 11198788407
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303cc0d00c803e00c4c310000c00f00000d
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 15038788407
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fcc0d00c803e00c4c310000c00f00000d
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 1086788407
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03cc00f00fc03c03f000000c00f000cc0
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0d00c803e0034c0d30c43313cc430d
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 1150788467
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03403cd0cfc4303100fc4000d3f330f0cc0f330f0000000030000c3300031
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3ccfcf33c3cc00f30c3cc0cf333cfbc03e03cf8003e000c80f32300fbcf3e
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1150788527
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f30030c3330f000000c00f003f00
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200f8c0d3cc43f10034f0d
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1150788547
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31f300ccc00c4f000000c00f003f00
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200f830d0fc400d3034f0d
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1150788567
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31f300ccc00c4f000000c00f003f00
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e0cf8f0d0fc400d3034032
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 1150788727
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f03fc0f00fc0ff03f003303c000000c003c03cc0
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80f30c34f0d00c83f1003433100c4c313cc4c0d
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 1150788747
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc31fff0031f3f3f3c33f0ffcff03f00f303c000000c003c03c3c
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80f30cc8fcd00c803e3334c0d3c34ff133c43f100343cd
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1150788767
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff80f300c800d303403e30c4ffc00c7c000000c0033f03f1
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 1214788407
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f30003130c4f000000c00f003f00
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e0cf80323034f0d33343f2
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 1278788407
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccc0d00c803e00c4c310000c00f00000d
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 85508407
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe300c00d3034032f00003100030003000c31
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 95108407
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc033034032003803130c4c000003000f00000d
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 117508407
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc0f303f0003030c0f00330000030003000f00
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0cf0d00c803e0034c0d30c43313cc430d
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 120708467
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f1cc3c73031000c43031003c4300c3c030300000000c0003c003f00c
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f3003000f8c03ef00f80032300c8300dfc3c4000dcc037c032
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 120708487
noncomputable def c302tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc00f00fc03c0000030003000300
noncomputable def c302tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc33c0c0c3300c3303cc00030c0c
noncomputable def c302tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12480) c302tlll c302tllr
noncomputable def c302tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc4c31fc30031c0c7c31
noncomputable def c302tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03700d3037cf103c70f133c400d
noncomputable def c302tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c302tlrl c302tlrr
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c302tll c302tlr
noncomputable def c302trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3340cdcc34f0dfc370cd
noncomputable def c302trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbf3200fb33230cbc320cc8f32
noncomputable def c302trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c302trll c302trlr
noncomputable def c302trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00cf3ef0f833eccfbf3e
noncomputable def c302trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330ff030c0f3033c0c0c3
noncomputable def c302trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c302trrl c302trrr
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tlll_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tlll.values = true := by
  decide +kernel
theorem c302tllr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tllr.values = true := by
  decide +kernel
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12480) c302tlll c302tllr (by decide +kernel) c302tlll_closed c302tllr_closed
theorem c302tlrl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tlrl.values = true := by
  decide +kernel
theorem c302tlrr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tlrr.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c302tlrl c302tlrr (by decide +kernel) c302tlrl_closed c302tlrr_closed
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trll_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trll.values = true := by
  decide +kernel
theorem c302trlr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trlr.values = true := by
  decide +kernel
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c302trll c302trlr (by decide +kernel) c302trll_closed c302trlr_closed
theorem c302trrl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trrl.values = true := by
  decide +kernel
theorem c302trrr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trrr.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c302trrl c302trrr (by decide +kernel) c302trrl_closed c302trrr_closed
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 120708687
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf0f3c30f3cc0c0f3c3cfc033003c00c000003000f0030c0
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d3037cf1c3c4cf10034f31fcc4c3100c7031f0c40f1
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc8c32f0cb33200c8ccdf3340cd3c37f0dc337032
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf03300fc03fc0f33e3cfbc3ec0f8c3e0cfbf3e
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 120708767
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3133f0ffc00c7c0000030003000c3c
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fe0ff80320fc400d303403e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 1403908407
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303c0f2303403200f803130c4c000003000f00000d
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 2683908407
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xd300343031000c4c0313c0c730003c003c00000000c0000c003f000
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c30cf003f830033c00c03f2000f830323c0340032003c8303e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 3963908407
noncomputable def c307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d3034c31f0c400df00003100030003003031
noncomputable def c307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf2f3c83f2f0c80f200cb03230cb0f2
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c307tll c307tlr
noncomputable def c307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb0fe33fbcfe30fbc3effc803ec0f80fe
noncomputable def c307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff00cc0f3ffbffe300fc0f
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tll.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tlr.values = true := by
  decide +kernel
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trl.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trr.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 5243908407
noncomputable def c308tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d00cb00df0c400d3034031c0c4c000003000f000c31
noncomputable def c308tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ecfc8ff2ffc8cf2f3c80f230cbc32c3c83f2
noncomputable def c308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c308tll c308tlr
noncomputable def c308trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc033ffbffe000fcfe0ffb0fef0f80fe33fb3fe
noncomputable def c308trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33cc0f003f00ff03cccf
noncomputable def c308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c308trl c308trr
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tll_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tll.values = true := by
  decide +kernel
theorem c308tlr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tlr.values = true := by
  decide +kernel
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c308tll c308tlr (by decide +kernel) c308tll_closed c308tlr_closed
theorem c308trl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308trl.values = true := by
  decide +kernel
theorem c308trr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308trr.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c308trl c308trr (by decide +kernel) c308trl_closed c308trr_closed
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 9083908407
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303c0f2303403200f803130c4c000003000f00000d
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 11643908407
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f300c00f00f803203c8003003403130c4c000003000f000c0d
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 14203908407
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc0f2303403200f803130c4c000003000f00000d
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 15483908407
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03430313c0c4000d3c003f00000000c0000c0000031
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff003f830030c0fc003e000c800f200fc8303e
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 16763908407
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c83f200c8c0df037c32f0c403130c4c000003000f00000d
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc03fff8c0330ffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 18043908407
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e0fc803e00c8c0df0340f2f0c403130c4c000003000f00000d
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcff300cffefffbcfe03f8cfe0ffbc03
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 127108427
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f800c00c4c000003000f000c31
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 127108447
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f800c00c4c000003000f000c31
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 127108467
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f800c00c4c000003000f000c31
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 127108487
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c300f8c0d00c800330c400c00c4c000003000f00000d
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 127108527
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f800c00c4c000003000f000c31
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 127108547
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f800c00c4c000003000f000c31
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 127108567
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f800c00c4c000003000f000c31
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 127108587
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c300f8c0d00c800330c400c00c4c000003000f00000d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 127108627
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f803c00c4c000003000f000c31
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 127108647
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f803c00c4c000003000f000c31
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 127108687
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f803c00c4c000003000f000c31
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 127108727
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0cf0cc003030c0f3033003c00c000003000f003f00
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0c0c300c803e300cc0d0c34f3130c43310034f0d
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 127108747
noncomputable def c327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc300f00fc03c0000030003003300
noncomputable def c327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf333c3cf3c3c00f303c30f033c
noncomputable def c327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15552) c327tll c327tlr
noncomputable def c327trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334c0d3c34cf130c4f3103c400d
noncomputable def c327trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cf03030c33e00c833200f8c03
noncomputable def c327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c327trl c327trr
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327tll_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tll.values = true := by
  decide +kernel
theorem c327tlr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tlr.values = true := by
  decide +kernel
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15552) c327tll c327tlr (by decide +kernel) c327tll_closed c327tlr_closed
theorem c327trl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327trl.values = true := by
  decide +kernel
theorem c327trr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327trr.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c327trl c327trr (by decide +kernel) c327trl_closed c327trr_closed
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 127108787
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f803c00c4c000003000f000c31
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 130308407
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03c0c8c32f0c800dc0340310000c00c0c4032
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 415108647
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc033034032003803130c7c000000c0000f000d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 447108647
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fc03cc000f03000000c00f000f00
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300f8c033c0cf0d3cc400d3034032
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 4226308767
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032000c4000d000c8c03c000003000000f3c03c
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00fcc00c300f3c03ff0f2003c830f23c3c83003
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 5506308767
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c0000f0032
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 568708467
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1000c400f10c3c4f00c0000030000c033f00c
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33003300fbc03e0c00fc032000340032300c8003e
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 568708487
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3323cc803200340cd30c8f0c00c4f000000c0030300f1
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33c0ff03c30cc03f00cf3e30f833ec00f303
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 568708687
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f100340cd30f0f3c0000c003c00031
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc33cf8c0300f8c3e0cfbc03
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 1851908407
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303c0f2303403200f803130c4c000003000f00000d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 3131908407
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303200034c00d000c80031000003000cc000c031
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cf0030c03c00fe00fc8003e0c0f83003
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 14651908407
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc03203c803e00c400d0000c00f000c0d
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 15931908407
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fc30030c0fc303e00fc8003e003f8003200034f00d000c400000c003f0003c0c400f2
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 15957508407
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc0d00c800e00c4c310000c00f00000d
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 15989508407
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4cc0f3000313c03f000000c00f0000c0
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e300cf030c34f0d3cc400d3034032
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 15995908407
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c034f03100034300dfc00000310000030003c0003031
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff0c00c003f0c0fc303e003c803f2000f800fe
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 15999108407
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3403130c4f313c03f000000c00f003cc0
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c0cf03030c0033c3403200f8c03
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 22338308447
noncomputable def c345tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0310cc33330c000c4300c000003000cc003300c
noncomputable def c345tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400cd30334000d303c40cf1333c4c00d
noncomputable def c345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c345tll c345tlr
noncomputable def c345trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3cccc830033c00c0332000c83032cc0c83332
noncomputable def c345trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccfc033f0ccfc303f0f30cfcc3000ff303f
noncomputable def c345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61635) c345trl c345trr
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c345t⟩
theorem c345tll_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tll.values = true := by
  decide +kernel
theorem c345tlr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tlr.values = true := by
  decide +kernel
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c345tll c345tlr (by decide +kernel) c345tll_closed c345tlr_closed
theorem c345trl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345trl.values = true := by
  decide +kernel
theorem c345trr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345trr.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61635) c345trl c345trr (by decide +kernel) c345trl_closed c345trr_closed
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 22338308467
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1000c400f10c3c4f00c0000030000c033f00c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03fcc00c003f300ffc032000340032300c83003
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 22338308487
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc032c00cc0300c40f10000c00303000d
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 22338308687
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f100340cd30f0f3c0000c003c00031
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33ffc0ccc3300fc033c0fcc3
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 725508407
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303403200380310000c00f00000d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 735108407
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc032003803300c400d0000c00f000c0d
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 757508407
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310300cc0f300f000000c00f003f00
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc03e30ccf0d0034c0d0c34032
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 760708467
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f13c3c40031003c430f10c030f00c0000030003c003f00c
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033cc0cc003e300fbc03e000c8c03200034300dcc037c032
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 760708487
noncomputable def c353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4f0c3033c0cfc33f003303c000000c003c03cc0
noncomputable def c353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334f0d0c3730dfc3700d3037cf1c3c4cf10037c0d
noncomputable def c353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c353tll c353tlr
noncomputable def c353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f803e3ccbf32c0fbc320ccb032f33403230cb332
noncomputable def c353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33ccff33c3ccc33f0cff3eccf8f3ec0cf333
noncomputable def c353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c353trl c353trr
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353tll_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tll.values = true := by
  decide +kernel
theorem c353tlr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tlr.values = true := by
  decide +kernel
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c353tll c353tlr (by decide +kernel) c353tll_closed c353tlr_closed
theorem c353trl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353trl.values = true := by
  decide +kernel
theorem c353trr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353trr.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c353trl c353trr (by decide +kernel) c353trl_closed c353trr_closed
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 760708687
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3cc030f0f000000c00f003f00
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37c0d3c3400dfcf003103c4c0d
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c354tll c354tlr
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3333cfc33fcf8c333ccc33e30fbc3e0cc8ccdf33403200f8f3e
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 2043908407
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c0f2303403200f803130c4c000003000f00000d
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 3323908407
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300d3c034c03100034c00d3c003f000000003000cc0000031
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c30333c0cc300f000f8303e0c0c800f200fc800fe
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 4603908407
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3037c0d00c70310000c00f00000d
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230cbc3203c8cf2
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c357tll c357tlr
noncomputable def c357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfef3f83fef0f80fe00fb03e30fb0fe
noncomputable def c357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ffff8c33f0cfc0f
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trl.values = true := by
  decide +kernel
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trr.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 5883908407
noncomputable def c358tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323037c0d00cb0310037c000000c0000c700d
noncomputable def c358tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30f8ff2ffc803ef3c83f203cb0f233cb3f2
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c358tll c358tlr
noncomputable def c358trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33fff8033c0cc3fecff8cfe03fb0fef3f8ffe
noncomputable def c358trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfc03cc0ff03cccf
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c358t⟩
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tll.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tlr.values = true := by
  decide +kernel
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trl.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trr.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 9723908407
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03203c803e00c400d0000c00f000c0d
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 12283908407
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03303c803e30cc00d3037c000000c0000c4032
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 14843908407
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fc03203c803e00c400d0000c00f000c0d
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 16123908407
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d3c0c4000d0c037f0000000030003c0000031
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc30330c0fc303e003c803f2000f800fe
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 17403908407
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803e00cbc3203c800d3037c000000c0000c7c0d
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff30cfc3330fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 18683908407
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f83f200c80f200f800d3037c000000c0000c7c0d
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffffe30cc3fe33fbcfe3ffbc33
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 767108427
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3303cc0320034c0d00f8c0c00c4c000003000f000c31
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 767108467
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d000c8003100034300d0c030f00c0000030003c003f00c
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cc00f30c3cf30f3f00f83033f00c8003e300fb3033
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 767108527
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0f3303403200f8c0c00c7c000000c00003000d
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 767108547
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303ccc0d00c803e30300310000c00f00000d
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 767108567
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303ccc0d00c803e30300310000c00f00000d
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 767108627
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303ccc0d00c803e30f00310000c00f00000d
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 767108727
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0f3c0f00fc0ff03f003303c000000c003c03cc0
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303cc03200f8c33303430d00c43310034f0d
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 767108747
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc400df0f0f3cfcf3f00f303c000000c003c00c3c
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333cc33e30ccf3300c83323c340cd333403e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 767108767
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3303cc0fe00c803e0ff800d3ff003130f00003003c0033f0c0d
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 789508587
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc300e000cc00320c034f00d00038f031000c43031fc00000000c000f00000030000d
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 789508787
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc00f300038f00d000c8300e0003400313c0c7f000000003000000f0300d
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 8479108407
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330003cf00d000c8300e000c4f031000003000fc000000d
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 25119108407
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3430313c0c7f0000000030003c0000031
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3033003cc300e3c0340032000380033
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part042
