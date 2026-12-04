import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c6021M : Machine 4 := unpackMachine4 2049799597
noncomputable def c6021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0f13337ccd33f3cfc00c00fcc3f00f1
noncomputable def c6021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf3fcfff3ffc83f3cfcf00f
noncomputable def c6021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c6021tl c6021tr
noncomputable def c6021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6021t⟩
theorem c6021tl_closed : every (GhostNGram.checkLocal c6021M c6021S 1) c6021tl.values = true := by
  decide +kernel
theorem c6021tr_closed : every (GhostNGram.checkLocal c6021M c6021S 1) c6021tr.values = true := by
  decide +kernel
theorem c6021t_closed : every (GhostNGram.checkLocal c6021M c6021S 1) c6021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c6021tl c6021tr (by decide +kernel) c6021tl_closed c6021tr_closed
noncomputable def c6021 : VerifiedNonhalting4 := ⟨c6021M,
  GhostNGram.check_neverHalts c6021M c6021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6021t_closed)⟩
noncomputable def c6022M : Machine 4 := unpackMachine4 2126567597
noncomputable def c6022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0f10fcb3f233f3cfc00c00fcc3f00f1
noncomputable def c6022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf3fcfff3f3383f3cfcf00f
noncomputable def c6022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c6022tl c6022tr
noncomputable def c6022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6022t⟩
theorem c6022tl_closed : every (GhostNGram.checkLocal c6022M c6022S 1) c6022tl.values = true := by
  decide +kernel
theorem c6022tr_closed : every (GhostNGram.checkLocal c6022M c6022S 1) c6022tr.values = true := by
  decide +kernel
theorem c6022t_closed : every (GhostNGram.checkLocal c6022M c6022S 1) c6022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c6022tl c6022tr (by decide +kernel) c6022tl_closed c6022tr_closed
noncomputable def c6022 : VerifiedNonhalting4 := ⟨c6022M,
  GhostNGram.check_neverHalts c6022M c6022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6022t_closed)⟩
noncomputable def c6023M : Machine 4 := unpackMachine4 2196967597
noncomputable def c6023tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033cccc30f000c30300cc33f0
noncomputable def c6023tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4ffc03c4cf133f03fcfcf00fcc3f33fc
noncomputable def c6023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c6023tll c6023tlr
noncomputable def c6023trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcccf3f3cc3f33f3bfceffc43f20f380f3
noncomputable def c6023trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcffc3c0cf303fc0f3c3cccf
noncomputable def c6023tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c6023trl c6023trr
noncomputable def c6023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c6023tl c6023tr
noncomputable def c6023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6023t⟩
theorem c6023tll_closed : every (GhostNGram.checkLocal c6023M c6023S 1) c6023tll.values = true := by
  decide +kernel
theorem c6023tlr_closed : every (GhostNGram.checkLocal c6023M c6023S 1) c6023tlr.values = true := by
  decide +kernel
theorem c6023tl_closed : every (GhostNGram.checkLocal c6023M c6023S 1) c6023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c6023tll c6023tlr (by decide +kernel) c6023tll_closed c6023tlr_closed
theorem c6023trl_closed : every (GhostNGram.checkLocal c6023M c6023S 1) c6023trl.values = true := by
  decide +kernel
theorem c6023trr_closed : every (GhostNGram.checkLocal c6023M c6023S 1) c6023trr.values = true := by
  decide +kernel
theorem c6023tr_closed : every (GhostNGram.checkLocal c6023M c6023S 1) c6023tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c6023trl c6023trr (by decide +kernel) c6023trl_closed c6023trr_closed
theorem c6023t_closed : every (GhostNGram.checkLocal c6023M c6023S 1) c6023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c6023tl c6023tr (by decide +kernel) c6023tl_closed c6023tr_closed
noncomputable def c6023 : VerifiedNonhalting4 := ⟨c6023M,
  GhostNGram.check_neverHalts c6023M c6023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6023t_closed)⟩
noncomputable def c6024M : Machine 4 := unpackMachine4 2228967597
noncomputable def c6024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f133c7cf1fff33fc3ff00f133f00fcc3f03f000c3030c0f03fc
noncomputable def c6024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf3fcfcf30fcfffe0ff8ffe33cfff3
noncomputable def c6024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6024tl c6024tr
noncomputable def c6024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6024t⟩
theorem c6024tl_closed : every (GhostNGram.checkLocal c6024M c6024S 1) c6024tl.values = true := by
  decide +kernel
theorem c6024tr_closed : every (GhostNGram.checkLocal c6024M c6024S 1) c6024tr.values = true := by
  decide +kernel
theorem c6024t_closed : every (GhostNGram.checkLocal c6024M c6024S 1) c6024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6024tl c6024tr (by decide +kernel) c6024tl_closed c6024tr_closed
noncomputable def c6024 : VerifiedNonhalting4 := ⟨c6024M,
  GhostNGram.check_neverHalts c6024M c6024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6024t_closed)⟩
noncomputable def c6025M : Machine 4 := unpackMachine4 3457775597
noncomputable def c6025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3340f1c3c700d33f3cfc00c003cf0f3031
noncomputable def c6025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf03cf0f30fcb3f23fc8c0f
noncomputable def c6025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c6025tl c6025tr
noncomputable def c6025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6025t⟩
theorem c6025tl_closed : every (GhostNGram.checkLocal c6025M c6025S 1) c6025tl.values = true := by
  decide +kernel
theorem c6025tr_closed : every (GhostNGram.checkLocal c6025M c6025S 1) c6025tr.values = true := by
  decide +kernel
theorem c6025t_closed : every (GhostNGram.checkLocal c6025M c6025S 1) c6025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c6025tl c6025tr (by decide +kernel) c6025tl_closed c6025tr_closed
noncomputable def c6025 : VerifiedNonhalting4 := ⟨c6025M,
  GhostNGram.check_neverHalts c6025M c6025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6025t_closed)⟩
noncomputable def c6026M : Machine 4 := unpackMachine4 2564991597
noncomputable def c6026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf0fc800e03c403033f00cd
noncomputable def c6026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6026t⟩
theorem c6026t_closed : every (GhostNGram.checkLocal c6026M c6026S 1) c6026t.values = true := by
  decide +kernel
noncomputable def c6026 : VerifiedNonhalting4 := ⟨c6026M,
  GhostNGram.check_neverHalts c6026M c6026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6026t_closed)⟩
noncomputable def c6027M : Machine 4 := unpackMachine4 2753799597
noncomputable def c6027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0fc803203c8003003403103c4c3c00c0c3033f00cd
noncomputable def c6027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6027t⟩
theorem c6027t_closed : every (GhostNGram.checkLocal c6027M c6027S 1) c6027t.values = true := by
  decide +kernel
noncomputable def c6027 : VerifiedNonhalting4 := ⟨c6027M,
  GhostNGram.check_neverHalts c6027M c6027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6027t_closed)⟩
noncomputable def c6028M : Machine 4 := unpackMachine4 3393799597
noncomputable def c6028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd30c80cdc3c400dc337cfc00c4c3c00c3c3033f00f1
noncomputable def c6028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcf033f0cf0f3c033003f3f2c3c83f23fcb00f
noncomputable def c6028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c6028tl c6028tr
noncomputable def c6028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6028t⟩
theorem c6028tl_closed : every (GhostNGram.checkLocal c6028M c6028S 1) c6028tl.values = true := by
  decide +kernel
theorem c6028tr_closed : every (GhostNGram.checkLocal c6028M c6028S 1) c6028tr.values = true := by
  decide +kernel
theorem c6028t_closed : every (GhostNGram.checkLocal c6028M c6028S 1) c6028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c6028tl c6028tr (by decide +kernel) c6028tl_closed c6028tr_closed
noncomputable def c6028 : VerifiedNonhalting4 := ⟨c6028M,
  GhostNGram.check_neverHalts c6028M c6028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6028t_closed)⟩
noncomputable def c6029M : Machine 4 := unpackMachine4 2590663597
noncomputable def c6029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f2333830f03c4c3d00c0cfcf0c40fd
noncomputable def c6029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6029t⟩
theorem c6029t_closed : every (GhostNGram.checkLocal c6029M c6029S 1) c6029t.values = true := by
  decide +kernel
noncomputable def c6029 : VerifiedNonhalting4 := ⟨c6029M,
  GhostNGram.check_neverHalts c6029M c6029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6029t_closed)⟩
noncomputable def c6030M : Machine 4 := unpackMachine4 2622663597
noncomputable def c6030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f43f233f80f100c0cfcf0c4c3d
noncomputable def c6030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6030t⟩
theorem c6030t_closed : every (GhostNGram.checkLocal c6030M c6030S 1) c6030t.values = true := by
  decide +kernel
noncomputable def c6030 : VerifiedNonhalting4 := ⟨c6030M,
  GhostNGram.check_neverHalts c6030M c6030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6030t_closed)⟩
noncomputable def c6031M : Machine 4 := unpackMachine4 2753879597
noncomputable def c6031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c703d33f3cfc00c0c30f0f3031
noncomputable def c6031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf3fc8c0333c83f2cfc8c0f
noncomputable def c6031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c6031tl c6031tr
noncomputable def c6031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6031t⟩
theorem c6031tl_closed : every (GhostNGram.checkLocal c6031M c6031S 1) c6031tl.values = true := by
  decide +kernel
theorem c6031tr_closed : every (GhostNGram.checkLocal c6031M c6031S 1) c6031tr.values = true := by
  decide +kernel
theorem c6031t_closed : every (GhostNGram.checkLocal c6031M c6031S 1) c6031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c6031tl c6031tr (by decide +kernel) c6031tl_closed c6031tr_closed
noncomputable def c6031 : VerifiedNonhalting4 := ⟨c6031M,
  GhostNGram.check_neverHalts c6031M c6031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6031t_closed)⟩
noncomputable def c6032M : Machine 4 := unpackMachine4 2945879597
noncomputable def c6032tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f030fc3c3f03cfc3c0f0033c000c00330300f0c33c
noncomputable def c6032tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd003f4c0fd033f4ccf1003c4c0f1033c4c03d
noncomputable def c6032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c6032tll c6032tlr
noncomputable def c6032trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30c30f30c30330f33f2cc3c803f20cfcb3003
noncomputable def c6032trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cfcc33c03cf0cf3f330f0c03f300f0cc3c30cf
noncomputable def c6032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c6032trl c6032trr
noncomputable def c6032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c6032tl c6032tr
noncomputable def c6032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c6032t⟩
theorem c6032tll_closed : every (GhostNGram.checkLocal c6032M c6032S 2) c6032tll.values = true := by
  decide +kernel
theorem c6032tlr_closed : every (GhostNGram.checkLocal c6032M c6032S 2) c6032tlr.values = true := by
  decide +kernel
theorem c6032tl_closed : every (GhostNGram.checkLocal c6032M c6032S 2) c6032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c6032tll c6032tlr (by decide +kernel) c6032tll_closed c6032tlr_closed
theorem c6032trl_closed : every (GhostNGram.checkLocal c6032M c6032S 2) c6032trl.values = true := by
  decide +kernel
theorem c6032trr_closed : every (GhostNGram.checkLocal c6032M c6032S 2) c6032trr.values = true := by
  decide +kernel
theorem c6032tr_closed : every (GhostNGram.checkLocal c6032M c6032S 2) c6032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c6032trl c6032trr (by decide +kernel) c6032trl_closed c6032trr_closed
theorem c6032t_closed : every (GhostNGram.checkLocal c6032M c6032S 2) c6032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c6032tl c6032tr (by decide +kernel) c6032tl_closed c6032tr_closed
noncomputable def c6032 : VerifiedNonhalting4 := ⟨c6032M,
  GhostNGram.check_neverHalts c6032M c6032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6032t_closed)⟩
noncomputable def c6033M : Machine 4 := unpackMachine4 3393879597
noncomputable def c6033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f7c32c3f703d03f4cfd03c7cfcc0c7c3c00c3c3033f30f1
noncomputable def c6033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf303fff230cf3f2f3c83f23fcbc0f
noncomputable def c6033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c6033tl c6033tr
noncomputable def c6033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6033t⟩
theorem c6033tl_closed : every (GhostNGram.checkLocal c6033M c6033S 1) c6033tl.values = true := by
  decide +kernel
theorem c6033tr_closed : every (GhostNGram.checkLocal c6033M c6033S 1) c6033tr.values = true := by
  decide +kernel
theorem c6033t_closed : every (GhostNGram.checkLocal c6033M c6033S 1) c6033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c6033tl c6033tr (by decide +kernel) c6033tl_closed c6033tr_closed
noncomputable def c6033 : VerifiedNonhalting4 := ⟨c6033M,
  GhostNGram.check_neverHalts c6033M c6033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6033t_closed)⟩
noncomputable def c6034M : Machine 4 := unpackMachine4 3585879597
noncomputable def c6034tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc0cff00ffc33ff0c0fc000c00ff03c0f030fc
noncomputable def c6034tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd00ff4c3fd03ff400fd003c40ff1300f4c0fd
noncomputable def c6034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c6034tll c6034tlr
noncomputable def c6034trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3ccfcc0ff30ffcf3033cc3c803f203fc833f3
noncomputable def c6034trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcfccf3c0fcf0ff3c03cfcc03c30cfcc33c33cf
noncomputable def c6034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c6034trl c6034trr
noncomputable def c6034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c6034tl c6034tr
noncomputable def c6034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c6034t⟩
theorem c6034tll_closed : every (GhostNGram.checkLocal c6034M c6034S 2) c6034tll.values = true := by
  decide +kernel
theorem c6034tlr_closed : every (GhostNGram.checkLocal c6034M c6034S 2) c6034tlr.values = true := by
  decide +kernel
theorem c6034tl_closed : every (GhostNGram.checkLocal c6034M c6034S 2) c6034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c6034tll c6034tlr (by decide +kernel) c6034tll_closed c6034tlr_closed
theorem c6034trl_closed : every (GhostNGram.checkLocal c6034M c6034S 2) c6034trl.values = true := by
  decide +kernel
theorem c6034trr_closed : every (GhostNGram.checkLocal c6034M c6034S 2) c6034trr.values = true := by
  decide +kernel
theorem c6034tr_closed : every (GhostNGram.checkLocal c6034M c6034S 2) c6034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c6034trl c6034trr (by decide +kernel) c6034trl_closed c6034trr_closed
theorem c6034t_closed : every (GhostNGram.checkLocal c6034M c6034S 2) c6034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c6034tl c6034tr (by decide +kernel) c6034tl_closed c6034tr_closed
noncomputable def c6034 : VerifiedNonhalting4 := ⟨c6034M,
  GhostNGram.check_neverHalts c6034M c6034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6034t_closed)⟩
noncomputable def c6035M : Machine 4 := unpackMachine4 3848175597
noncomputable def c6035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf0fc80ce03c403033f000d
noncomputable def c6035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6035t⟩
theorem c6035t_closed : every (GhostNGram.checkLocal c6035M c6035S 1) c6035t.values = true := by
  decide +kernel
noncomputable def c6035 : VerifiedNonhalting4 := ⟨c6035M,
  GhostNGram.check_neverHalts c6035M c6035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6035t_closed)⟩
noncomputable def c6036M : Machine 4 := unpackMachine4 3854599597
noncomputable def c6036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f2033800f03c40cd00c0c3033f0032
noncomputable def c6036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6036t⟩
theorem c6036t_closed : every (GhostNGram.checkLocal c6036M c6036S 1) c6036t.values = true := by
  decide +kernel
noncomputable def c6036 : VerifiedNonhalting4 := ⟨c6036M,
  GhostNGram.check_neverHalts c6036M c6036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6036t_closed)⟩
noncomputable def c6037M : Machine 4 := unpackMachine4 3854631597
noncomputable def c6037tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33430fc003c433f0000c030300c3c03ff0
noncomputable def c6037tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c00ce0003c0f3203f34003200cc803f2
noncomputable def c6037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c6037tl c6037tr
noncomputable def c6037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c6037t⟩
theorem c6037tl_closed : every (GhostNGram.checkLocal c6037M c6037S 2) c6037tl.values = true := by
  decide +kernel
theorem c6037tr_closed : every (GhostNGram.checkLocal c6037M c6037S 2) c6037tr.values = true := by
  decide +kernel
theorem c6037t_closed : every (GhostNGram.checkLocal c6037M c6037S 2) c6037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c6037tl c6037tr (by decide +kernel) c6037tl_closed c6037tr_closed
noncomputable def c6037 : VerifiedNonhalting4 := ⟨c6037M,
  GhostNGram.check_neverHalts c6037M c6037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6037t_closed)⟩
noncomputable def c6038M : Machine 4 := unpackMachine4 3854663597
noncomputable def c6038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00cb0f130f40fdf3f3c3100c0c3033f00f1
noncomputable def c6038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f00f0f3f3cfc338ccecfc8ff2033800f
noncomputable def c6038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6038tl c6038tr
noncomputable def c6038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6038t⟩
theorem c6038tl_closed : every (GhostNGram.checkLocal c6038M c6038S 1) c6038tl.values = true := by
  decide +kernel
theorem c6038tr_closed : every (GhostNGram.checkLocal c6038M c6038S 1) c6038tr.values = true := by
  decide +kernel
theorem c6038t_closed : every (GhostNGram.checkLocal c6038M c6038S 1) c6038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6038tl c6038tr (by decide +kernel) c6038tl_closed c6038tr_closed
noncomputable def c6038 : VerifiedNonhalting4 := ⟨c6038M,
  GhostNGram.check_neverHalts c6038M c6038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6038t_closed)⟩
noncomputable def c6039M : Machine 4 := unpackMachine4 3854679597
noncomputable def c6039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f4032f3f00f100c0c3033f30f1
noncomputable def c6039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303c3cfcf3f0cecfc8ff2033800f
noncomputable def c6039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6039tl c6039tr
noncomputable def c6039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6039t⟩
theorem c6039tl_closed : every (GhostNGram.checkLocal c6039M c6039S 1) c6039tl.values = true := by
  decide +kernel
theorem c6039tr_closed : every (GhostNGram.checkLocal c6039M c6039S 1) c6039tr.values = true := by
  decide +kernel
theorem c6039t_closed : every (GhostNGram.checkLocal c6039M c6039S 1) c6039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6039tl c6039tr (by decide +kernel) c6039tl_closed c6039tr_closed
noncomputable def c6039 : VerifiedNonhalting4 := ⟨c6039M,
  GhostNGram.check_neverHalts c6039M c6039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6039t_closed)⟩
noncomputable def c6040M : Machine 4 := unpackMachine4 3854695597
noncomputable def c6040tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3238ddb515250071ba0521c01c6e800038003694000000006014838000180720e00006001250071ba0
noncomputable def c6040tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x43900000e0a4a40e37ab992900000e080090e37aa90000000ca064a4000389d4390000e2764a90e37aa9
noncomputable def c6040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520221185748) c6040tll c6040tlr
noncomputable def c6040trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4951bd732a4a4000374600011bd73280090e3753604951bd728952546f5ca20024000d4da4a90e37536
noncomputable def c6040trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x54951bb659c00046ed96704951bb659c125007145f0494000103d487000040f000001b647d525007145f
noncomputable def c6040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453115530442) c6040trl c6040trr
noncomputable def c6040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c6040tl c6040tr
noncomputable def c6040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6e01c40018000), (unpackWindows 8 3 5 0x92a400494872a4a049487224a40000), c6040t⟩
theorem c6040tll_closed : every (GhostNGram.checkLocal c6040M c6040S 2) c6040tll.values = true := by
  decide +kernel
theorem c6040tlr_closed : every (GhostNGram.checkLocal c6040M c6040S 2) c6040tlr.values = true := by
  decide +kernel
theorem c6040tl_closed : every (GhostNGram.checkLocal c6040M c6040S 2) c6040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520221185748) c6040tll c6040tlr (by decide +kernel) c6040tll_closed c6040tlr_closed
theorem c6040trl_closed : every (GhostNGram.checkLocal c6040M c6040S 2) c6040trl.values = true := by
  decide +kernel
theorem c6040trr_closed : every (GhostNGram.checkLocal c6040M c6040S 2) c6040trr.values = true := by
  decide +kernel
theorem c6040tr_closed : every (GhostNGram.checkLocal c6040M c6040S 2) c6040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453115530442) c6040trl c6040trr (by decide +kernel) c6040trl_closed c6040trr_closed
theorem c6040t_closed : every (GhostNGram.checkLocal c6040M c6040S 2) c6040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c6040tl c6040tr (by decide +kernel) c6040tl_closed c6040tr_closed
noncomputable def c6040 : VerifiedNonhalting4 := ⟨c6040M,
  GhostNGram.check_neverHalts c6040M c6040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6040t_closed)⟩
noncomputable def c6041M : Machine 4 := unpackMachine4 3854711597
noncomputable def c6041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f2033800f03c40fd00c0c3033f0032
noncomputable def c6041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6041t⟩
theorem c6041t_closed : every (GhostNGram.checkLocal c6041M c6041S 1) c6041t.values = true := by
  decide +kernel
noncomputable def c6041 : VerifiedNonhalting4 := ⟨c6041M,
  GhostNGram.check_neverHalts c6041M c6041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6041t_closed)⟩
noncomputable def c6042M : Machine 4 := unpackMachine4 3883439597
noncomputable def c6042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2c3c83f2f0cbccd30c80f2c3c7cfc03c4c3c00c3c3033f0ccd
noncomputable def c6042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33ff0f033c3cfcc3f0fe0c3cc3effc803e03f8f0f
noncomputable def c6042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c6042tl c6042tr
noncomputable def c6042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6042t⟩
theorem c6042tl_closed : every (GhostNGram.checkLocal c6042M c6042S 1) c6042tl.values = true := by
  decide +kernel
theorem c6042tr_closed : every (GhostNGram.checkLocal c6042M c6042S 1) c6042tr.values = true := by
  decide +kernel
theorem c6042t_closed : every (GhostNGram.checkLocal c6042M c6042S 1) c6042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c6042tl c6042tr (by decide +kernel) c6042tl_closed c6042tr_closed
noncomputable def c6042 : VerifiedNonhalting4 := ⟨c6042M,
  GhostNGram.check_neverHalts c6042M c6042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6042t_closed)⟩
noncomputable def c6043M : Machine 4 := unpackMachine4 3883495597
noncomputable def c6043tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c4f3fcfcff000f1cc3f033fc000c3f0300c3f333fc
noncomputable def c6043tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03e30fcbc3f20c0f803f2fc3f4f032fc0cb03f2
noncomputable def c6043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c6043tll c6043tlr
noncomputable def c6043trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cf30ffbc3fe00f3c03fec03f830fecc3fb03fe
noncomputable def c6043trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcff0f3c0fcfc3f3fcfcf
noncomputable def c6043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50127) c6043trl c6043trr
noncomputable def c6043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c6043tl c6043tr
noncomputable def c6043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c6043t⟩
theorem c6043tll_closed : every (GhostNGram.checkLocal c6043M c6043S 2) c6043tll.values = true := by
  decide +kernel
theorem c6043tlr_closed : every (GhostNGram.checkLocal c6043M c6043S 2) c6043tlr.values = true := by
  decide +kernel
theorem c6043tl_closed : every (GhostNGram.checkLocal c6043M c6043S 2) c6043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c6043tll c6043tlr (by decide +kernel) c6043tll_closed c6043tlr_closed
theorem c6043trl_closed : every (GhostNGram.checkLocal c6043M c6043S 2) c6043trl.values = true := by
  decide +kernel
theorem c6043trr_closed : every (GhostNGram.checkLocal c6043M c6043S 2) c6043trr.values = true := by
  decide +kernel
theorem c6043tr_closed : every (GhostNGram.checkLocal c6043M c6043S 2) c6043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50127) c6043trl c6043trr (by decide +kernel) c6043trl_closed c6043trr_closed
theorem c6043t_closed : every (GhostNGram.checkLocal c6043M c6043S 2) c6043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c6043tl c6043tr (by decide +kernel) c6043tl_closed c6043tr_closed
noncomputable def c6043 : VerifiedNonhalting4 := ⟨c6043M,
  GhostNGram.check_neverHalts c6043M c6043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6043t_closed)⟩
noncomputable def c6044M : Machine 4 := unpackMachine4 3883519597
noncomputable def c6044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f7c32f3f00f100c3c3033f30f1
noncomputable def c6044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0fe3fcbff230fb0fe
noncomputable def c6044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6044tl c6044tr
noncomputable def c6044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6044t⟩
theorem c6044tl_closed : every (GhostNGram.checkLocal c6044M c6044S 1) c6044tl.values = true := by
  decide +kernel
theorem c6044tr_closed : every (GhostNGram.checkLocal c6044M c6044S 1) c6044tr.values = true := by
  decide +kernel
theorem c6044t_closed : every (GhostNGram.checkLocal c6044M c6044S 1) c6044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6044tl c6044tr (by decide +kernel) c6044tl_closed c6044tr_closed
noncomputable def c6044 : VerifiedNonhalting4 := ⟨c6044M,
  GhostNGram.check_neverHalts c6044M c6044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6044t_closed)⟩
noncomputable def c6045M : Machine 4 := unpackMachine4 3886599597
noncomputable def c6045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334032f3f00f100c0c3033f30f1
noncomputable def c6045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303c3cfcf3f0fecfc8ff203f800f
noncomputable def c6045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6045tl c6045tr
noncomputable def c6045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6045t⟩
theorem c6045tl_closed : every (GhostNGram.checkLocal c6045M c6045S 1) c6045tl.values = true := by
  decide +kernel
theorem c6045tr_closed : every (GhostNGram.checkLocal c6045M c6045S 1) c6045tr.values = true := by
  decide +kernel
theorem c6045t_closed : every (GhostNGram.checkLocal c6045M c6045S 1) c6045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6045tl c6045tr (by decide +kernel) c6045tl_closed c6045tr_closed
noncomputable def c6045 : VerifiedNonhalting4 := ⟨c6045M,
  GhostNGram.check_neverHalts c6045M c6045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6045t_closed)⟩
noncomputable def c6046M : Machine 4 := unpackMachine4 3886663597
noncomputable def c6046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f230f40fdc3f7c3103c4cfc00c0c30f3f30f1
noncomputable def c6046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03c3cfcf3ccfef3f80fe3fcbff2c3f8c0f
noncomputable def c6046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6046tl c6046tr
noncomputable def c6046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6046t⟩
theorem c6046tl_closed : every (GhostNGram.checkLocal c6046M c6046S 1) c6046tl.values = true := by
  decide +kernel
theorem c6046tr_closed : every (GhostNGram.checkLocal c6046M c6046S 1) c6046tr.values = true := by
  decide +kernel
theorem c6046t_closed : every (GhostNGram.checkLocal c6046M c6046S 1) c6046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6046tl c6046tr (by decide +kernel) c6046tl_closed c6046tr_closed
noncomputable def c6046 : VerifiedNonhalting4 := ⟨c6046M,
  GhostNGram.check_neverHalts c6046M c6046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6046t_closed)⟩
noncomputable def c6047M : Machine 4 := unpackMachine4 3886679597
noncomputable def c6047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c6047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0fecfc8ff203f8c0f
noncomputable def c6047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6047tl c6047tr
noncomputable def c6047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6047t⟩
theorem c6047tl_closed : every (GhostNGram.checkLocal c6047M c6047S 1) c6047tl.values = true := by
  decide +kernel
theorem c6047tr_closed : every (GhostNGram.checkLocal c6047M c6047S 1) c6047tr.values = true := by
  decide +kernel
theorem c6047t_closed : every (GhostNGram.checkLocal c6047M c6047S 1) c6047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6047tl c6047tr (by decide +kernel) c6047tl_closed c6047tr_closed
noncomputable def c6047 : VerifiedNonhalting4 := ⟨c6047M,
  GhostNGram.check_neverHalts c6047M c6047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6047t_closed)⟩
noncomputable def c6048M : Machine 4 := unpackMachine4 3886695597
noncomputable def c6048tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7a1f1bd6e80125d6f5ba07a1e01c6e80125c6f5ba05a1f1bd6e80003deb7694049601c6e81e838000180000000006016838000180000e000da516878071ba0
noncomputable def c6048tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24b40e37abd43d038deaf50f4000389d002438deab40095eb7aad0000000ca040005eb72817a1f5bd6e8000046f5bc800015bd6f224b4000389d
noncomputable def c6048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1548292676512) c6048tll c6048tlr
noncomputable def c6048trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92d17addf590f45eb77d643d0000df1a4b40e377d643d038ddf5800056e53820024000d6d90f4000038243d17adeaf64b4000038200000194e080095eb75b6
noncomputable def c6048trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1687d6f545f7a1f5bd517d687c6f545f7a1f1bd517c125d6f545f5a1e01c517de87807145f7a1e000103c000006d91f00015bb647c125c6f545f
noncomputable def c6048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78785807375) c6048trl c6048trr
noncomputable def c6048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522318863037) c6048tl c6048tr
noncomputable def c6048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17adc71bd6f58dea01c40018000), (unpackWindows 7 3 5 0x49e87ad0f049687a24b40000), c6048t⟩
theorem c6048tll_closed : every (GhostNGram.checkLocal c6048M c6048S 2) c6048tll.values = true := by
  decide +kernel
theorem c6048tlr_closed : every (GhostNGram.checkLocal c6048M c6048S 2) c6048tlr.values = true := by
  decide +kernel
theorem c6048tl_closed : every (GhostNGram.checkLocal c6048M c6048S 2) c6048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1548292676512) c6048tll c6048tlr (by decide +kernel) c6048tll_closed c6048tlr_closed
theorem c6048trl_closed : every (GhostNGram.checkLocal c6048M c6048S 2) c6048trl.values = true := by
  decide +kernel
theorem c6048trr_closed : every (GhostNGram.checkLocal c6048M c6048S 2) c6048trr.values = true := by
  decide +kernel
theorem c6048tr_closed : every (GhostNGram.checkLocal c6048M c6048S 2) c6048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78785807375) c6048trl c6048trr (by decide +kernel) c6048trl_closed c6048trr_closed
theorem c6048t_closed : every (GhostNGram.checkLocal c6048M c6048S 2) c6048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522318863037) c6048tl c6048tr (by decide +kernel) c6048tl_closed c6048tr_closed
noncomputable def c6048 : VerifiedNonhalting4 := ⟨c6048M,
  GhostNGram.check_neverHalts c6048M c6048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6048t_closed)⟩
noncomputable def c6049M : Machine 4 := unpackMachine4 3886703597
noncomputable def c6049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2ccfc4c0fd300c800f1000c330300c3f033f1
noncomputable def c6049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3c03cf0cf3c300f303f80ffe33ffb300f
noncomputable def c6049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c6049tl c6049tr
noncomputable def c6049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c6049t⟩
theorem c6049tl_closed : every (GhostNGram.checkLocal c6049M c6049S 2) c6049tl.values = true := by
  decide +kernel
theorem c6049tr_closed : every (GhostNGram.checkLocal c6049M c6049S 2) c6049tr.values = true := by
  decide +kernel
theorem c6049t_closed : every (GhostNGram.checkLocal c6049M c6049S 2) c6049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c6049tl c6049tr (by decide +kernel) c6049tl_closed c6049tr_closed
noncomputable def c6049 : VerifiedNonhalting4 := ⟨c6049M,
  GhostNGram.check_neverHalts c6049M c6049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6049t_closed)⟩
noncomputable def c6050M : Machine 4 := unpackMachine4 3886711597
noncomputable def c6050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c6050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0fecfc8ff203f8c0f
noncomputable def c6050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6050tl c6050tr
noncomputable def c6050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6050t⟩
theorem c6050tl_closed : every (GhostNGram.checkLocal c6050M c6050S 1) c6050tl.values = true := by
  decide +kernel
theorem c6050tr_closed : every (GhostNGram.checkLocal c6050M c6050S 1) c6050tr.values = true := by
  decide +kernel
theorem c6050t_closed : every (GhostNGram.checkLocal c6050M c6050S 1) c6050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6050tl c6050tr (by decide +kernel) c6050tl_closed c6050tr_closed
noncomputable def c6050 : VerifiedNonhalting4 := ⟨c6050M,
  GhostNGram.check_neverHalts c6050M c6050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6050t_closed)⟩
noncomputable def c6051M : Machine 4 := unpackMachine4 5249767597
noncomputable def c6051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3f2000c00f00c40f100c0c3c33f00f2
noncomputable def c6051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6051t⟩
theorem c6051t_closed : every (GhostNGram.checkLocal c6051M c6051S 1) c6051t.values = true := by
  decide +kernel
noncomputable def c6051 : VerifiedNonhalting4 := ⟨c6051M,
  GhostNGram.check_neverHalts c6051M c6051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6051t_closed)⟩
noncomputable def c6052M : Machine 4 := unpackMachine4 5313783597
noncomputable def c6052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0fc803203c8003003403103c4c3c00c0c3033f00cd
noncomputable def c6052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6052t⟩
theorem c6052t_closed : every (GhostNGram.checkLocal c6052M c6052S 1) c6052t.values = true := by
  decide +kernel
noncomputable def c6052 : VerifiedNonhalting4 := ⟨c6052M,
  GhostNGram.check_neverHalts c6052M c6052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6052t_closed)⟩
noncomputable def c6053M : Machine 4 := unpackMachine4 5313799597
noncomputable def c6053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3f2000c00f03c40cd00c0c3033f0032
noncomputable def c6053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6053t⟩
theorem c6053t_closed : every (GhostNGram.checkLocal c6053M c6053S 1) c6053t.values = true := by
  decide +kernel
noncomputable def c6053 : VerifiedNonhalting4 := ⟨c6053M,
  GhostNGram.check_neverHalts c6053M c6053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6053t_closed)⟩
noncomputable def c6054M : Machine 4 := unpackMachine4 5313831597
noncomputable def c6054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3f200c8332000c0cd3ff00f13fc003030c0cf033f03cd
noncomputable def c6054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6054t⟩
theorem c6054t_closed : every (GhostNGram.checkLocal c6054M c6054S 1) c6054t.values = true := by
  decide +kernel
noncomputable def c6054 : VerifiedNonhalting4 := ⟨c6054M,
  GhostNGram.check_neverHalts c6054M c6054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6054t_closed)⟩
noncomputable def c6055M : Machine 4 := unpackMachine4 5313839597
noncomputable def c6055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0c0c3f2000c00f00c80f10334c3c00c0c3033f00f2
noncomputable def c6055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6055t⟩
theorem c6055t_closed : every (GhostNGram.checkLocal c6055M c6055S 1) c6055t.values = true := by
  decide +kernel
noncomputable def c6055 : VerifiedNonhalting4 := ⟨c6055M,
  GhostNGram.check_neverHalts c6055M c6055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6055t_closed)⟩
noncomputable def c6056M : Machine 4 := unpackMachine4 5313855597
noncomputable def c6056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0fc8003003c0f103f4c3c00c0c3033f0032
noncomputable def c6056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6056t⟩
theorem c6056t_closed : every (GhostNGram.checkLocal c6056M c6056S 1) c6056t.values = true := by
  decide +kernel
noncomputable def c6056 : VerifiedNonhalting4 := ⟨c6056M,
  GhostNGram.check_neverHalts c6056M c6056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6056t_closed)⟩
noncomputable def c6057M : Machine 4 := unpackMachine4 5313879597
noncomputable def c6057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80fdc3f4032f3f00f100c0c3033f30f1
noncomputable def c6057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf003cc0f3fc8003c00c0cf
noncomputable def c6057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6057tl c6057tr
noncomputable def c6057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6057t⟩
theorem c6057tl_closed : every (GhostNGram.checkLocal c6057M c6057S 1) c6057tl.values = true := by
  decide +kernel
theorem c6057tr_closed : every (GhostNGram.checkLocal c6057M c6057S 1) c6057tr.values = true := by
  decide +kernel
theorem c6057t_closed : every (GhostNGram.checkLocal c6057M c6057S 1) c6057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6057tl c6057tr (by decide +kernel) c6057tl_closed c6057tr_closed
noncomputable def c6057 : VerifiedNonhalting4 := ⟨c6057M,
  GhostNGram.check_neverHalts c6057M c6057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6057t_closed)⟩
noncomputable def c6058M : Machine 4 := unpackMachine4 5313895597
noncomputable def c6058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000c0320fc800f0fc4ffc03c43f000c0c3033f00fd
noncomputable def c6058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6058t⟩
theorem c6058t_closed : every (GhostNGram.checkLocal c6058M c6058S 1) c6058t.values = true := by
  decide +kernel
noncomputable def c6058 : VerifiedNonhalting4 := ⟨c6058M,
  GhostNGram.check_neverHalts c6058M c6058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6058t_closed)⟩
noncomputable def c6059M : Machine 4 := unpackMachine4 5313903597
noncomputable def c6059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c00300c83f2003c0f10fc4cfc00c0c303ff00fd
noncomputable def c6059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6059t⟩
theorem c6059t_closed : every (GhostNGram.checkLocal c6059M c6059S 1) c6059t.values = true := by
  decide +kernel
noncomputable def c6059 : VerifiedNonhalting4 := ⟨c6059M,
  GhostNGram.check_neverHalts c6059M c6059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6059t_closed)⟩
noncomputable def c6060M : Machine 4 := unpackMachine4 5313911597
noncomputable def c6060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3f2000c00f03c40fd00c0c3033f0032
noncomputable def c6060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6060t⟩
theorem c6060t_closed : every (GhostNGram.checkLocal c6060M c6060S 1) c6060t.values = true := by
  decide +kernel
noncomputable def c6060 : VerifiedNonhalting4 := ⟨c6060M,
  GhostNGram.check_neverHalts c6060M c6060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6060t_closed)⟩
noncomputable def c6061M : Machine 4 := unpackMachine4 5902567597
noncomputable def c6061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf03c43f200c0cfc30c40ce
noncomputable def c6061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6061t⟩
theorem c6061t_closed : every (GhostNGram.checkLocal c6061M c6061S 1) c6061t.values = true := by
  decide +kernel
noncomputable def c6061 : VerifiedNonhalting4 := ⟨c6061M,
  GhostNGram.check_neverHalts c6061M c6061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6061t_closed)⟩
noncomputable def c6062M : Machine 4 := unpackMachine4 5918567597
noncomputable def c6062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf00cc0ce0f383333fc40f133c4ffc00c0cfc30c43f2
noncomputable def c6062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6062t⟩
theorem c6062t_closed : every (GhostNGram.checkLocal c6062M c6062S 1) c6062t.values = true := by
  decide +kernel
noncomputable def c6062 : VerifiedNonhalting4 := ⟨c6062M,
  GhostNGram.check_neverHalts c6062M c6062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6062t_closed)⟩
noncomputable def c6063M : Machine 4 := unpackMachine4 5924967597
noncomputable def c6063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c0fe00cc00f30c40f100c0c3c33f03f2
noncomputable def c6063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6063t⟩
theorem c6063t_closed : every (GhostNGram.checkLocal c6063M c6063S 1) c6063t.values = true := by
  decide +kernel
noncomputable def c6063 : VerifiedNonhalting4 := ⟨c6063M,
  GhostNGram.check_neverHalts c6063M c6063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6063t_closed)⟩
noncomputable def c6064M : Machine 4 := unpackMachine4 5934567597
noncomputable def c6064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83f2cfc8ff230c40f100c0cfcf3f30f1
noncomputable def c6064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc33c3cfcf3cc0f00cf033003c0cf
noncomputable def c6064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c6064tl c6064tr
noncomputable def c6064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6064t⟩
theorem c6064tl_closed : every (GhostNGram.checkLocal c6064M c6064S 1) c6064tl.values = true := by
  decide +kernel
theorem c6064tr_closed : every (GhostNGram.checkLocal c6064M c6064S 1) c6064tr.values = true := by
  decide +kernel
theorem c6064t_closed : every (GhostNGram.checkLocal c6064M c6064S 1) c6064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c6064tl c6064tr (by decide +kernel) c6064tl_closed c6064tr_closed
noncomputable def c6064 : VerifiedNonhalting4 := ⟨c6064M,
  GhostNGram.check_neverHalts c6064M c6064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6064t_closed)⟩
noncomputable def c6065M : Machine 4 := unpackMachine4 5940967597
noncomputable def c6065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0330fc80fe003cc3103c4cfc00c03f03ff03f1
noncomputable def c6065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6065t⟩
theorem c6065t_closed : every (GhostNGram.checkLocal c6065M c6065S 1) c6065t.values = true := by
  decide +kernel
noncomputable def c6065 : VerifiedNonhalting4 := ⟨c6065M,
  GhostNGram.check_neverHalts c6065M c6065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6065t_closed)⟩
noncomputable def c6066M : Machine 4 := unpackMachine4 5944167597
noncomputable def c6066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf03f8033003c0f10fc4ffc00c0cfc30c43f2
noncomputable def c6066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6066t⟩
theorem c6066t_closed : every (GhostNGram.checkLocal c6066M c6066S 1) c6066t.values = true := by
  decide +kernel
noncomputable def c6066 : VerifiedNonhalting4 := ⟨c6066M,
  GhostNGram.check_neverHalts c6066M c6066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6066t_closed)⟩
noncomputable def c6067M : Machine 4 := unpackMachine4 5947367597
noncomputable def c6067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf03c43f200c0cfc30c40fe
noncomputable def c6067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6067t⟩
theorem c6067t_closed : every (GhostNGram.checkLocal c6067M c6067S 1) c6067t.values = true := by
  decide +kernel
noncomputable def c6067 : VerifiedNonhalting4 := ⟨c6067M,
  GhostNGram.check_neverHalts c6067M c6067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6067t_closed)⟩
noncomputable def c6068M : Machine 4 := unpackMachine4 5953783597
noncomputable def c6068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd30c80f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c6068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cf3fc8033c3c83f2cfc800f
noncomputable def c6068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c6068tl c6068tr
noncomputable def c6068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6068t⟩
theorem c6068tl_closed : every (GhostNGram.checkLocal c6068M c6068S 1) c6068tl.values = true := by
  decide +kernel
theorem c6068tr_closed : every (GhostNGram.checkLocal c6068M c6068S 1) c6068tr.values = true := by
  decide +kernel
theorem c6068t_closed : every (GhostNGram.checkLocal c6068M c6068S 1) c6068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c6068tl c6068tr (by decide +kernel) c6068tl_closed c6068tr_closed
noncomputable def c6068 : VerifiedNonhalting4 := ⟨c6068M,
  GhostNGram.check_neverHalts c6068M c6068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6068t_closed)⟩
noncomputable def c6069M : Machine 4 := unpackMachine4 5953799597
noncomputable def c6069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4ccd30cbcfc00c3c3033f00f1
noncomputable def c6069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc33c3cfcf3f00f3fc8033003c0cf
noncomputable def c6069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6069tl c6069tr
noncomputable def c6069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6069t⟩
theorem c6069tl_closed : every (GhostNGram.checkLocal c6069M c6069S 1) c6069tl.values = true := by
  decide +kernel
theorem c6069tr_closed : every (GhostNGram.checkLocal c6069M c6069S 1) c6069tr.values = true := by
  decide +kernel
theorem c6069t_closed : every (GhostNGram.checkLocal c6069M c6069S 1) c6069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6069tl c6069tr (by decide +kernel) c6069tl_closed c6069tr_closed
noncomputable def c6069 : VerifiedNonhalting4 := ⟨c6069M,
  GhostNGram.check_neverHalts c6069M c6069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6069t_closed)⟩
noncomputable def c6070M : Machine 4 := unpackMachine4 5953823597
noncomputable def c6070tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1870076d25c392000ec770e60076d250000000ca06b8f8eda8f4c63e3b6a3d1cc48003b1d757e3b6a3d00038003894003e3b6a3d1c9380001800000000060189380001807566000163018f8eda8f4
noncomputable def c6070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x18c5b5dfba00316d77ee9d5c5b5dfbac3920000e0b18c0edaeb973120000e08000006538206303b6bae400c0edaeb975703b6bae6b870edaeb1c61c01db4941870edaeb1c61c3b6bac6b8c0edaeb9
noncomputable def c6070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2991176772901) c6070tll c6070tlr
noncomputable def c6070trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xc0003747000001c707dd5c000072fae1c000120f18c5b5dfe2c398000120c187000060f06316d77f8800c5b5dfe275716d77f880005b5dfe2c6316d77eeb0ea80039dac3ab6d77f8ab8c5b5dfe2
noncomputable def c6070trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x318c5b51c7f06316d471feb8c5b51c7f00316d471fc0005b51c7fc3ab6d471fdd5c5b51c7fae1c01dabaf0ea800bc4f061c01dabaeb8c0eda74775703b69d1c18c0eda747c6303b69d1f1870076aeb
noncomputable def c6070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3236800327) c6070trl c6070trr
noncomputable def c6070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2992614268858) c6070tl c6070tr
noncomputable def c6070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1db401d80018000), (unpackWindows 13 3 5 0x6318ae300c61d5c0018c3ab8c3ab87030ec3998725cc48000), c6070t⟩
theorem c6070tll_closed : every (GhostNGram.checkLocal c6070M c6070S 2) c6070tll.values = true := by
  decide +kernel
theorem c6070tlr_closed : every (GhostNGram.checkLocal c6070M c6070S 2) c6070tlr.values = true := by
  decide +kernel
theorem c6070tl_closed : every (GhostNGram.checkLocal c6070M c6070S 2) c6070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2991176772901) c6070tll c6070tlr (by decide +kernel) c6070tll_closed c6070tlr_closed
theorem c6070trl_closed : every (GhostNGram.checkLocal c6070M c6070S 2) c6070trl.values = true := by
  decide +kernel
theorem c6070trr_closed : every (GhostNGram.checkLocal c6070M c6070S 2) c6070trr.values = true := by
  decide +kernel
theorem c6070tr_closed : every (GhostNGram.checkLocal c6070M c6070S 2) c6070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3236800327) c6070trl c6070trr (by decide +kernel) c6070trl_closed c6070trr_closed
theorem c6070t_closed : every (GhostNGram.checkLocal c6070M c6070S 2) c6070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2992614268858) c6070tl c6070tr (by decide +kernel) c6070tl_closed c6070tr_closed
noncomputable def c6070 : VerifiedNonhalting4 := ⟨c6070M,
  GhostNGram.check_neverHalts c6070M c6070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6070t_closed)⟩
noncomputable def c6071M : Machine 4 := unpackMachine4 5953855597
noncomputable def c6071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133f4c3233f3cfc00c3c30f0f00f1
noncomputable def c6071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cfc03c0cf3fc8033003f0cf
noncomputable def c6071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6071tl c6071tr
noncomputable def c6071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c6071t⟩
theorem c6071tl_closed : every (GhostNGram.checkLocal c6071M c6071S 1) c6071tl.values = true := by
  decide +kernel
theorem c6071tr_closed : every (GhostNGram.checkLocal c6071M c6071S 1) c6071tr.values = true := by
  decide +kernel
theorem c6071t_closed : every (GhostNGram.checkLocal c6071M c6071S 1) c6071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6071tl c6071tr (by decide +kernel) c6071tl_closed c6071tr_closed
noncomputable def c6071 : VerifiedNonhalting4 := ⟨c6071M,
  GhostNGram.check_neverHalts c6071M c6071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6071t_closed)⟩
noncomputable def c6072M : Machine 4 := unpackMachine4 5953879597
noncomputable def c6072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cfdf3f4c32f3f00f100c3c3033f30f1
noncomputable def c6072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf003fc0fffc8033c0cc0cf
noncomputable def c6072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c6072tl c6072tr
noncomputable def c6072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6072t⟩
theorem c6072tl_closed : every (GhostNGram.checkLocal c6072M c6072S 1) c6072tl.values = true := by
  decide +kernel
theorem c6072tr_closed : every (GhostNGram.checkLocal c6072M c6072S 1) c6072tr.values = true := by
  decide +kernel
theorem c6072t_closed : every (GhostNGram.checkLocal c6072M c6072S 1) c6072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c6072tl c6072tr (by decide +kernel) c6072tl_closed c6072tr_closed
noncomputable def c6072 : VerifiedNonhalting4 := ⟨c6072M,
  GhostNGram.check_neverHalts c6072M c6072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6072t_closed)⟩
noncomputable def c6073M : Machine 4 := unpackMachine4 5953903597
noncomputable def c6073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00ccc320fc800f33f40f10fc4cfc00c3c303ff03fd
noncomputable def c6073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6073t⟩
theorem c6073t_closed : every (GhostNGram.checkLocal c6073M c6073S 1) c6073t.values = true := by
  decide +kernel
noncomputable def c6073 : VerifiedNonhalting4 := ⟨c6073M,
  GhostNGram.check_neverHalts c6073M c6073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6073t_closed)⟩
noncomputable def c6074M : Machine 4 := unpackMachine4 5953919597
noncomputable def c6074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3f200cc00f03c4cfd00c3c3033f0c32
noncomputable def c6074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6074t⟩
theorem c6074t_closed : every (GhostNGram.checkLocal c6074M c6074S 1) c6074t.values = true := by
  decide +kernel
noncomputable def c6074 : VerifiedNonhalting4 := ⟨c6074M,
  GhostNGram.check_neverHalts c6074M c6074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6074t_closed)⟩
noncomputable def c6075M : Machine 4 := unpackMachine4 10261063597
noncomputable def c6075tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaa56f9412340000dbba9d0001280ca052b480002810000000ca06a95800048d000e01b776015480b07ac05532cc1eb00038003694000000006000003e50180000f280da50003c06ddd8
noncomputable def c6075tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a583e49c00ae60f927000001b6c7ea95be59826000107ca158000406db1f000036d8e08000006538200010194e0800a806d4ed0553280d6d52b4c1f2cc1002b01b53b6a958005826
noncomputable def c6075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91402286517) c6075tl c6075tr
noncomputable def c6075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3e5983e52cc1f2800b0cc1e583e036806d000b280c0018000), (unpackWindows 4 3 5 0x2b54ac1548000), c6075t⟩
theorem c6075tl_closed : every (GhostNGram.checkLocal c6075M c6075S 2) c6075tl.values = true := by
  decide +kernel
theorem c6075tr_closed : every (GhostNGram.checkLocal c6075M c6075S 2) c6075tr.values = true := by
  decide +kernel
theorem c6075t_closed : every (GhostNGram.checkLocal c6075M c6075S 2) c6075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91402286517) c6075tl c6075tr (by decide +kernel) c6075tl_closed c6075tr_closed
noncomputable def c6075 : VerifiedNonhalting4 := ⟨c6075M,
  GhostNGram.check_neverHalts c6075M c6075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6075t_closed)⟩
noncomputable def c6076M : Machine 4 := unpackMachine4 10270663597
noncomputable def c6076tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04003806dcd04ad20000a04003c2eecc0000000006000038003694000ee83b300003deeecc0
noncomputable def c6076tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d37bdeee4134ba17bb904d30bdeee413480035b5000036e667400041d999d0001776667413495d0bb9
noncomputable def c6076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2651471217805) c6076tll c6076tlr
noncomputable def c6076trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a560015c980005dd0382000036d0e0800000653820026e839394009c2ee4e500277bb939400041d0382
noncomputable def c6076trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17bba13c0003a0e84f00010bba13c000006da1f0026e85dc98009c2f772600277bddc9813480ae82f
noncomputable def c6076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2573010726) c6076trl c6076trr
noncomputable def c6076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2550584549) c6076tl c6076tr
noncomputable def c6076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbdef0bddd0b95d0bddd0bb9d0700ae00da00140018000), (unpackWindows 4 3 5 0x2734ac1348000), c6076t⟩
theorem c6076tll_closed : every (GhostNGram.checkLocal c6076M c6076S 2) c6076tll.values = true := by
  decide +kernel
theorem c6076tlr_closed : every (GhostNGram.checkLocal c6076M c6076S 2) c6076tlr.values = true := by
  decide +kernel
theorem c6076tl_closed : every (GhostNGram.checkLocal c6076M c6076S 2) c6076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2651471217805) c6076tll c6076tlr (by decide +kernel) c6076tll_closed c6076tlr_closed
theorem c6076trl_closed : every (GhostNGram.checkLocal c6076M c6076S 2) c6076trl.values = true := by
  decide +kernel
theorem c6076trr_closed : every (GhostNGram.checkLocal c6076M c6076S 2) c6076trr.values = true := by
  decide +kernel
theorem c6076tr_closed : every (GhostNGram.checkLocal c6076M c6076S 2) c6076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2573010726) c6076trl c6076trr (by decide +kernel) c6076trl_closed c6076trr_closed
theorem c6076t_closed : every (GhostNGram.checkLocal c6076M c6076S 2) c6076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2550584549) c6076tl c6076tr (by decide +kernel) c6076tl_closed c6076tr_closed
noncomputable def c6076 : VerifiedNonhalting4 := ⟨c6076M,
  GhostNGram.check_neverHalts c6076M c6076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6076t_closed)⟩
noncomputable def c6077M : Machine 4 := unpackMachine4 11713767597
noncomputable def c6077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f20c0c0cf3ff00f100c0c3c33f00f2
noncomputable def c6077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6077t⟩
theorem c6077t_closed : every (GhostNGram.checkLocal c6077M c6077S 1) c6077t.values = true := by
  decide +kernel
noncomputable def c6077 : VerifiedNonhalting4 := ⟨c6077M,
  GhostNGram.check_neverHalts c6077M c6077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6077t_closed)⟩
noncomputable def c6078M : Machine 4 := unpackMachine4 12353823597
noncomputable def c6078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1fff0031f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c6078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf0c3c0330ccc0cf0fc80f233c8c323334fcd3cc8ff2
noncomputable def c6078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c6078tl c6078tr
noncomputable def c6078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c6078t⟩
theorem c6078tl_closed : every (GhostNGram.checkLocal c6078M c6078S 1) c6078tl.values = true := by
  decide +kernel
theorem c6078tr_closed : every (GhostNGram.checkLocal c6078M c6078S 1) c6078tr.values = true := by
  decide +kernel
theorem c6078t_closed : every (GhostNGram.checkLocal c6078M c6078S 1) c6078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c6078tl c6078tr (by decide +kernel) c6078tl_closed c6078tr_closed
noncomputable def c6078 : VerifiedNonhalting4 := ⟨c6078M,
  GhostNGram.check_neverHalts c6078M c6078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6078t_closed)⟩
noncomputable def c6079M : Machine 4 := unpackMachine4 12353903597
noncomputable def c6079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffc33f3cfcfff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c6079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c30f00cc333333ccf20fc8c320ff4ffd3cc8ff2
noncomputable def c6079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c6079tl c6079tr
noncomputable def c6079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c6079t⟩
theorem c6079tl_closed : every (GhostNGram.checkLocal c6079M c6079S 1) c6079tl.values = true := by
  decide +kernel
theorem c6079tr_closed : every (GhostNGram.checkLocal c6079M c6079S 1) c6079tr.values = true := by
  decide +kernel
theorem c6079t_closed : every (GhostNGram.checkLocal c6079M c6079S 1) c6079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c6079tl c6079tr (by decide +kernel) c6079tl_closed c6079tr_closed
noncomputable def c6079 : VerifiedNonhalting4 := ⟨c6079M,
  GhostNGram.check_neverHalts c6079M c6079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6079t_closed)⟩
noncomputable def c6080M : Machine 4 := unpackMachine4 12353919597
noncomputable def c6080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c6080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0ccc30f333c3f23fc8f323ff4c3233c8033
noncomputable def c6080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c6080tl c6080tr
noncomputable def c6080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c6080t⟩
theorem c6080tl_closed : every (GhostNGram.checkLocal c6080M c6080S 1) c6080tl.values = true := by
  decide +kernel
theorem c6080tr_closed : every (GhostNGram.checkLocal c6080M c6080S 1) c6080tr.values = true := by
  decide +kernel
theorem c6080t_closed : every (GhostNGram.checkLocal c6080M c6080S 1) c6080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c6080tl c6080tr (by decide +kernel) c6080tl_closed c6080tr_closed
noncomputable def c6080 : VerifiedNonhalting4 := ⟨c6080M,
  GhostNGram.check_neverHalts c6080M c6080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6080t_closed)⟩
noncomputable def c6081M : Machine 4 := unpackMachine4 15425775597
noncomputable def c6081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f2330c0f100c303c33f0ccd
noncomputable def c6081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6081t⟩
theorem c6081t_closed : every (GhostNGram.checkLocal c6081M c6081S 1) c6081t.values = true := by
  decide +kernel
noncomputable def c6081 : VerifiedNonhalting4 := ⟨c6081M,
  GhostNGram.check_neverHalts c6081M c6081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6081t_closed)⟩
noncomputable def c6082M : Machine 4 := unpackMachine4 15489775597
noncomputable def c6082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c700d3337cfc00c303c33f00f1
noncomputable def c6082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccc3cfc8ff2ffcbcc3
noncomputable def c6082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6082tl c6082tr
noncomputable def c6082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6082t⟩
theorem c6082tl_closed : every (GhostNGram.checkLocal c6082M c6082S 1) c6082tl.values = true := by
  decide +kernel
theorem c6082tr_closed : every (GhostNGram.checkLocal c6082M c6082S 1) c6082tr.values = true := by
  decide +kernel
theorem c6082t_closed : every (GhostNGram.checkLocal c6082M c6082S 1) c6082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6082tl c6082tr (by decide +kernel) c6082tl_closed c6082tr_closed
noncomputable def c6082 : VerifiedNonhalting4 := ⟨c6082M,
  GhostNGram.check_neverHalts c6082M c6082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6082t_closed)⟩
noncomputable def c6083M : Machine 4 := unpackMachine4 15745775597
noncomputable def c6083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330c3ff33343f2030f33c33f303c00c03300cf00f1
noncomputable def c6083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c6083t⟩
theorem c6083t_closed : every (GhostNGram.checkLocal c6083M c6083S 1) c6083t.values = true := by
  decide +kernel
noncomputable def c6083 : VerifiedNonhalting4 := ⟨c6083M,
  GhostNGram.check_neverHalts c6083M c6083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6083t_closed)⟩
noncomputable def c6084M : Machine 4 := unpackMachine4 15809775597
noncomputable def c6084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfccff303c00c00f00fc30fc
noncomputable def c6084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccc33f0cfcd0fc430d33343f2
noncomputable def c6084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c6084tl c6084tr
noncomputable def c6084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6084t⟩
theorem c6084tl_closed : every (GhostNGram.checkLocal c6084M c6084S 1) c6084tl.values = true := by
  decide +kernel
theorem c6084tr_closed : every (GhostNGram.checkLocal c6084M c6084S 1) c6084tr.values = true := by
  decide +kernel
theorem c6084t_closed : every (GhostNGram.checkLocal c6084M c6084S 1) c6084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c6084tl c6084tr (by decide +kernel) c6084tl_closed c6084tr_closed
noncomputable def c6084 : VerifiedNonhalting4 := ⟨c6084M,
  GhostNGram.check_neverHalts c6084M c6084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6084t_closed)⟩
noncomputable def c6085M : Machine 4 := unpackMachine4 16385775597
noncomputable def c6085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff30fc00c03f0c0f0cfc
noncomputable def c6085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f33fcc3f20fc4ccd3f34cf3
noncomputable def c6085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c6085tl c6085tr
noncomputable def c6085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6085t⟩
theorem c6085tl_closed : every (GhostNGram.checkLocal c6085M c6085S 1) c6085tl.values = true := by
  decide +kernel
theorem c6085tr_closed : every (GhostNGram.checkLocal c6085M c6085S 1) c6085tr.values = true := by
  decide +kernel
theorem c6085t_closed : every (GhostNGram.checkLocal c6085M c6085S 1) c6085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c6085tl c6085tr (by decide +kernel) c6085tl_closed c6085tr_closed
noncomputable def c6085 : VerifiedNonhalting4 := ⟨c6085M,
  GhostNGram.check_neverHalts c6085M c6085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6085t_closed)⟩
noncomputable def c6086M : Machine 4 := unpackMachine4 16449775597
noncomputable def c6086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff33fc3ff30fc00c303c03f0cfc
noncomputable def c6086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f33fcc3f233343cd3f34cf3
noncomputable def c6086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c6086tl c6086tr
noncomputable def c6086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6086t⟩
theorem c6086tl_closed : every (GhostNGram.checkLocal c6086M c6086S 1) c6086tl.values = true := by
  decide +kernel
theorem c6086tr_closed : every (GhostNGram.checkLocal c6086M c6086S 1) c6086tr.values = true := by
  decide +kernel
theorem c6086t_closed : every (GhostNGram.checkLocal c6086M c6086S 1) c6086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c6086tl c6086tr (by decide +kernel) c6086tl_closed c6086tr_closed
noncomputable def c6086 : VerifiedNonhalting4 := ⟨c6086M,
  GhostNGram.check_neverHalts c6086M c6086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6086t_closed)⟩
noncomputable def c6087M : Machine 4 := unpackMachine4 16577775597
noncomputable def c6087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f233cc0f100c303c33f0ccd
noncomputable def c6087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6087t⟩
theorem c6087t_closed : every (GhostNGram.checkLocal c6087M c6087S 1) c6087t.values = true := by
  decide +kernel
noncomputable def c6087 : VerifiedNonhalting4 := ⟨c6087M,
  GhostNGram.check_neverHalts c6087M c6087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6087t_closed)⟩
noncomputable def c6088M : Machine 4 := unpackMachine4 15364991597
noncomputable def c6088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff00e3fcbff20ffc3f23337ccd03c403033f3cfcc3c73f2
noncomputable def c6088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6088t⟩
theorem c6088t_closed : every (GhostNGram.checkLocal c6088M c6088S 1) c6088t.values = true := by
  decide +kernel
noncomputable def c6088 : VerifiedNonhalting4 := ⟨c6088M,
  GhostNGram.check_neverHalts c6088M c6088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6088t_closed)⟩
noncomputable def c6089M : Machine 4 := unpackMachine4 15380991597
noncomputable def c6089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f2003b00e03c40cd00c0c3033f0ccd
noncomputable def c6089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6089t⟩
theorem c6089t_closed : every (GhostNGram.checkLocal c6089M c6089S 1) c6089t.values = true := by
  decide +kernel
noncomputable def c6089 : VerifiedNonhalting4 := ⟨c6089M,
  GhostNGram.check_neverHalts c6089M c6089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6089t_closed)⟩
noncomputable def c6090M : Machine 4 := unpackMachine4 15412991597
noncomputable def c6090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3ff00f10fc4ff000c0cf00fc0cfc
noncomputable def c6090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3fecff80fe3f343f2c0fb0fe
noncomputable def c6090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c6090tl c6090tr
noncomputable def c6090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6090t⟩
theorem c6090tl_closed : every (GhostNGram.checkLocal c6090M c6090S 1) c6090tl.values = true := by
  decide +kernel
theorem c6090tr_closed : every (GhostNGram.checkLocal c6090M c6090S 1) c6090tr.values = true := by
  decide +kernel
theorem c6090t_closed : every (GhostNGram.checkLocal c6090M c6090S 1) c6090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c6090tl c6090tr (by decide +kernel) c6090tl_closed c6090tr_closed
noncomputable def c6090 : VerifiedNonhalting4 := ⟨c6090M,
  GhostNGram.check_neverHalts c6090M c6090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6090t_closed)⟩
noncomputable def c6091M : Machine 4 := unpackMachine4 15371399597
noncomputable def c6091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403203370cd3334c3103c4cfc00c0c30f3f30f1
noncomputable def c6091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc0fc3ffcffc0cec33bff2cfc8ff2003803f
noncomputable def c6091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6091tl c6091tr
noncomputable def c6091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6091t⟩
theorem c6091tl_closed : every (GhostNGram.checkLocal c6091M c6091S 1) c6091tl.values = true := by
  decide +kernel
theorem c6091tr_closed : every (GhostNGram.checkLocal c6091M c6091S 1) c6091tr.values = true := by
  decide +kernel
theorem c6091t_closed : every (GhostNGram.checkLocal c6091M c6091S 1) c6091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6091tl c6091tr (by decide +kernel) c6091tl_closed c6091tr_closed
noncomputable def c6091 : VerifiedNonhalting4 := ⟨c6091M,
  GhostNGram.check_neverHalts c6091M c6091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6091t_closed)⟩
noncomputable def c6092M : Machine 4 := unpackMachine4 15374599597
noncomputable def c6092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8ccdf3343f230c40f100c0cfcf3f30f1
noncomputable def c6092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc03fffc80cec33b03f
noncomputable def c6092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c6092tl c6092tr
noncomputable def c6092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6092t⟩
theorem c6092tl_closed : every (GhostNGram.checkLocal c6092M c6092S 1) c6092tl.values = true := by
  decide +kernel
theorem c6092tr_closed : every (GhostNGram.checkLocal c6092M c6092S 1) c6092tr.values = true := by
  decide +kernel
theorem c6092t_closed : every (GhostNGram.checkLocal c6092M c6092S 1) c6092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c6092tl c6092tr (by decide +kernel) c6092tl_closed c6092tr_closed
noncomputable def c6092 : VerifiedNonhalting4 := ⟨c6092M,
  GhostNGram.check_neverHalts c6092M c6092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6092t_closed)⟩
noncomputable def c6093M : Machine 4 := unpackMachine4 15380999597
noncomputable def c6093tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc433f1ccfc43cf1cc3c40cf1cf3c400f10f3f330310fcc000300ccc00f300c3f030f1
noncomputable def c6093tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff03cfccf3f00cfccfce300fcc33f30f38c0ce00f383ccd0c3340ccd00fc80fce
noncomputable def c6093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c6093tl c6093tr
noncomputable def c6093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c6093t⟩
theorem c6093tl_closed : every (GhostNGram.checkLocal c6093M c6093S 2) c6093tl.values = true := by
  decide +kernel
theorem c6093tr_closed : every (GhostNGram.checkLocal c6093M c6093S 2) c6093tr.values = true := by
  decide +kernel
theorem c6093t_closed : every (GhostNGram.checkLocal c6093M c6093S 2) c6093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c6093tl c6093tr (by decide +kernel) c6093tl_closed c6093tr_closed
noncomputable def c6093 : VerifiedNonhalting4 := ⟨c6093M,
  GhostNGram.check_neverHalts c6093M c6093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6093t_closed)⟩
noncomputable def c6094M : Machine 4 := unpackMachine4 15403399597
noncomputable def c6094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcb0f13337ccdf3f0c3100c3c3033f00f1
noncomputable def c6094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff03fb0fe3fcbff230fb03f
noncomputable def c6094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6094tl c6094tr
noncomputable def c6094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6094t⟩
theorem c6094tl_closed : every (GhostNGram.checkLocal c6094M c6094S 1) c6094tl.values = true := by
  decide +kernel
theorem c6094tr_closed : every (GhostNGram.checkLocal c6094M c6094S 1) c6094tr.values = true := by
  decide +kernel
theorem c6094t_closed : every (GhostNGram.checkLocal c6094M c6094S 1) c6094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6094tl c6094tr (by decide +kernel) c6094tl_closed c6094tr_closed
noncomputable def c6094 : VerifiedNonhalting4 := ⟨c6094M,
  GhostNGram.check_neverHalts c6094M c6094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6094t_closed)⟩
noncomputable def c6095M : Machine 4 := unpackMachine4 15406599597
noncomputable def c6095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff23337ccd0fcbc3103c7cfc00c0cfc30c70f1
noncomputable def c6095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f0fff3fff3fb03f03fb0fe33f8c3f
noncomputable def c6095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c6095tl c6095tr
noncomputable def c6095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6095t⟩
theorem c6095tl_closed : every (GhostNGram.checkLocal c6095M c6095S 1) c6095tl.values = true := by
  decide +kernel
theorem c6095tr_closed : every (GhostNGram.checkLocal c6095M c6095S 1) c6095tr.values = true := by
  decide +kernel
theorem c6095t_closed : every (GhostNGram.checkLocal c6095M c6095S 1) c6095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c6095tl c6095tr (by decide +kernel) c6095tl_closed c6095tr_closed
noncomputable def c6095 : VerifiedNonhalting4 := ⟨c6095M,
  GhostNGram.check_neverHalts c6095M c6095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6095t_closed)⟩
noncomputable def c6096M : Machine 4 := unpackMachine4 15412999597
noncomputable def c6096t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f00ffc0fcd00fc8c0fecc0c400f1000c033f00c3f030cd
noncomputable def c6096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c6096t⟩
theorem c6096t_closed : every (GhostNGram.checkLocal c6096M c6096S 2) c6096t.values = true := by
  decide +kernel
noncomputable def c6096 : VerifiedNonhalting4 := ⟨c6096M,
  GhostNGram.check_neverHalts c6096M c6096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6096t_closed)⟩
noncomputable def c6097M : Machine 4 := unpackMachine4 15419399597
noncomputable def c6097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4ccdf334c3100c0cfcf3f00f1
noncomputable def c6097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fff0fe3fcbff203fb03f
noncomputable def c6097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6097tl c6097tr
noncomputable def c6097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6097t⟩
theorem c6097tl_closed : every (GhostNGram.checkLocal c6097M c6097S 1) c6097tl.values = true := by
  decide +kernel
theorem c6097tr_closed : every (GhostNGram.checkLocal c6097M c6097S 1) c6097tr.values = true := by
  decide +kernel
theorem c6097t_closed : every (GhostNGram.checkLocal c6097M c6097S 1) c6097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6097tl c6097tr (by decide +kernel) c6097tl_closed c6097tr_closed
noncomputable def c6097 : VerifiedNonhalting4 := ⟨c6097M,
  GhostNGram.check_neverHalts c6097M c6097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6097t_closed)⟩
noncomputable def c6098M : Machine 4 := unpackMachine4 15403439597
noncomputable def c6098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccdf337c3203c4cf100c3c3033f3cf1
noncomputable def c6098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cfcf3ffcfcffe33fbcfe0ffbffe
noncomputable def c6098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c6098tl c6098tr
noncomputable def c6098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6098t⟩
theorem c6098tl_closed : every (GhostNGram.checkLocal c6098M c6098S 1) c6098tl.values = true := by
  decide +kernel
theorem c6098tr_closed : every (GhostNGram.checkLocal c6098M c6098S 1) c6098tr.values = true := by
  decide +kernel
theorem c6098t_closed : every (GhostNGram.checkLocal c6098M c6098S 1) c6098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c6098tl c6098tr (by decide +kernel) c6098tl_closed c6098tr_closed
noncomputable def c6098 : VerifiedNonhalting4 := ⟨c6098M,
  GhostNGram.check_neverHalts c6098M c6098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6098t_closed)⟩
noncomputable def c6099M : Machine 4 := unpackMachine4 15413063597
noncomputable def c6099tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd3c3f400f13c0f7f03d3cff3f3fc000c030fc0cff3f031
noncomputable def c6099tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffc03ff03ffc3fff00fc8f0fe0cff4f3fdfcff7f0fe
noncomputable def c6099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c6099tl c6099tr
noncomputable def c6099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6099t⟩
theorem c6099tl_closed : every (GhostNGram.checkLocal c6099M c6099S 2) c6099tl.values = true := by
  decide +kernel
theorem c6099tr_closed : every (GhostNGram.checkLocal c6099M c6099S 2) c6099tr.values = true := by
  decide +kernel
theorem c6099t_closed : every (GhostNGram.checkLocal c6099M c6099S 2) c6099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c6099tl c6099tr (by decide +kernel) c6099tl_closed c6099tr_closed
noncomputable def c6099 : VerifiedNonhalting4 := ⟨c6099M,
  GhostNGram.check_neverHalts c6099M c6099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6099t_closed)⟩
noncomputable def c6100M : Machine 4 := unpackMachine4 15422663597
noncomputable def c6100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe0fc8cfe0fffc3d33f7c3100c0cfc03c7cfd
noncomputable def c6100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6100t⟩
theorem c6100t_closed : every (GhostNGram.checkLocal c6100M c6100S 1) c6100t.values = true := by
  decide +kernel
noncomputable def c6100 : VerifiedNonhalting4 := ⟨c6100M,
  GhostNGram.check_neverHalts c6100M c6100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6100t_closed)⟩
noncomputable def c6101M : Machine 4 := unpackMachine4 15381071597
noncomputable def c6101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f130f7c3c00c3c3030f0cfc
noncomputable def c6101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfff3ffc0ef3f7c320fc80ff
noncomputable def c6101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c6101tl c6101tr
noncomputable def c6101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6101t⟩
theorem c6101tl_closed : every (GhostNGram.checkLocal c6101M c6101S 1) c6101tl.values = true := by
  decide +kernel
theorem c6101tr_closed : every (GhostNGram.checkLocal c6101M c6101S 1) c6101tr.values = true := by
  decide +kernel
theorem c6101t_closed : every (GhostNGram.checkLocal c6101M c6101S 1) c6101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c6101tl c6101tr (by decide +kernel) c6101tl_closed c6101tr_closed
noncomputable def c6101 : VerifiedNonhalting4 := ⟨c6101M,
  GhostNGram.check_neverHalts c6101M c6101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6101t_closed)⟩
noncomputable def c6102M : Machine 4 := unpackMachine4 15413071597
noncomputable def c6102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fcbc3e03c403033f0cfd
noncomputable def c6102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6102t⟩
theorem c6102t_closed : every (GhostNGram.checkLocal c6102M c6102S 1) c6102t.values = true := by
  decide +kernel
noncomputable def c6102 : VerifiedNonhalting4 := ⟨c6102M,
  GhostNGram.check_neverHalts c6102M c6102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6102t_closed)⟩
noncomputable def c6103M : Machine 4 := unpackMachine4 15371479597
noncomputable def c6103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7c3103c4cfc00c0c30f3f30f1
noncomputable def c6103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fc3ffcffcccef33bff2cfc8ff2c038c3f
noncomputable def c6103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6103tl c6103tr
noncomputable def c6103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6103t⟩
theorem c6103tl_closed : every (GhostNGram.checkLocal c6103M c6103S 1) c6103tl.values = true := by
  decide +kernel
theorem c6103tr_closed : every (GhostNGram.checkLocal c6103M c6103S 1) c6103tr.values = true := by
  decide +kernel
theorem c6103t_closed : every (GhostNGram.checkLocal c6103M c6103S 1) c6103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6103tl c6103tr (by decide +kernel) c6103tl_closed c6103tr_closed
noncomputable def c6103 : VerifiedNonhalting4 := ⟨c6103M,
  GhostNGram.check_neverHalts c6103M c6103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6103t_closed)⟩
noncomputable def c6104M : Machine 4 := unpackMachine4 15374679597
noncomputable def c6104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233f7cfd0fcbc3103c7cfc00c0cfc30c70f1
noncomputable def c6104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f0fff3fff33803f033b0ce333b03f
noncomputable def c6104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c6104tl c6104tr
noncomputable def c6104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6104t⟩
theorem c6104tl_closed : every (GhostNGram.checkLocal c6104M c6104S 1) c6104tl.values = true := by
  decide +kernel
theorem c6104tr_closed : every (GhostNGram.checkLocal c6104M c6104S 1) c6104tr.values = true := by
  decide +kernel
theorem c6104t_closed : every (GhostNGram.checkLocal c6104M c6104S 1) c6104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c6104tl c6104tr (by decide +kernel) c6104tl_closed c6104tr_closed
noncomputable def c6104 : VerifiedNonhalting4 := ⟨c6104M,
  GhostNGram.check_neverHalts c6104M c6104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6104t_closed)⟩
noncomputable def c6105M : Machine 4 := unpackMachine4 15387479597
noncomputable def c6105tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf331fccc4fc313c0c7f031ff0c43f300c3f03c30000c030300ccc03cfc
noncomputable def c6105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f430fdfcfc4fff1fffc4fcf1ff3c4f0f1ffcc400f1fc3c4f3f1
noncomputable def c6105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c6105tll c6105tlr
noncomputable def c6105trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cce3f33830ce03c383f0e3c3380c0e00c380c320f3f4003200fc8330e
noncomputable def c6105trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcfc03ff0ccfcf33f0fcfcf03f0f0fcffce3cf383fce0c0fcfc3f
noncomputable def c6105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c6105trl c6105trr
noncomputable def c6105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c6105tl c6105tr
noncomputable def c6105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c6105t⟩
theorem c6105tll_closed : every (GhostNGram.checkLocal c6105M c6105S 2) c6105tll.values = true := by
  decide +kernel
theorem c6105tlr_closed : every (GhostNGram.checkLocal c6105M c6105S 2) c6105tlr.values = true := by
  decide +kernel
theorem c6105tl_closed : every (GhostNGram.checkLocal c6105M c6105S 2) c6105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c6105tll c6105tlr (by decide +kernel) c6105tll_closed c6105tlr_closed
theorem c6105trl_closed : every (GhostNGram.checkLocal c6105M c6105S 2) c6105trl.values = true := by
  decide +kernel
theorem c6105trr_closed : every (GhostNGram.checkLocal c6105M c6105S 2) c6105trr.values = true := by
  decide +kernel
theorem c6105tr_closed : every (GhostNGram.checkLocal c6105M c6105S 2) c6105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c6105trl c6105trr (by decide +kernel) c6105trl_closed c6105trr_closed
theorem c6105t_closed : every (GhostNGram.checkLocal c6105M c6105S 2) c6105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c6105tl c6105tr (by decide +kernel) c6105tl_closed c6105tr_closed
noncomputable def c6105 : VerifiedNonhalting4 := ⟨c6105M,
  GhostNGram.check_neverHalts c6105M c6105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6105t_closed)⟩
noncomputable def c6106M : Machine 4 := unpackMachine4 15403479597
noncomputable def c6106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fc3ff33f83f2f0fbcfef3f40f133f4cfc00c3c30f0c7c32
noncomputable def c6106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6106t⟩
theorem c6106t_closed : every (GhostNGram.checkLocal c6106M c6106S 1) c6106t.values = true := by
  decide +kernel
noncomputable def c6106 : VerifiedNonhalting4 := ⟨c6106M,
  GhostNGram.check_neverHalts c6106M c6106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6106t_closed)⟩
noncomputable def c6107M : Machine 4 := unpackMachine4 15406679597
noncomputable def c6107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfef3fbc3f03c4cfd00c0cfcf0c43f2
noncomputable def c6107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6107t⟩
theorem c6107t_closed : every (GhostNGram.checkLocal c6107M c6107S 1) c6107t.values = true := by
  decide +kernel
noncomputable def c6107 : VerifiedNonhalting4 := ⟨c6107M,
  GhostNGram.check_neverHalts c6107M c6107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6107t_closed)⟩
noncomputable def c6108M : Machine 4 := unpackMachine4 15419479597
noncomputable def c6108tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9c7715d59af20016fb400000032810026000d6d400997715d5000f1dc6bb26b48000281000000006000038003694000e5dc6bb33778000281
noncomputable def c6108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x179b8005dbebe6e00176f81358005da6002602ee2b8009ee3b8aecdf31dc6fb400000653829af25dc6fb737c9771bed9af31dc6fb40006e3b382
noncomputable def c6108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113551341) c6108tll c6108tlr
noncomputable def c6108trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x179bc771de6be6f1dc779979b9771de6be6e5dc7798135c771de69af3b8ee37b37cee3b8de00011dc773a6bc80bb8decdf202ee3781359771de6
noncomputable def c6108trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6fb8ef31ef9b80bbcc704d7b8ef31d79bee3bcc70001b8d667c13580bbcc75e6e0001e5ef9b8000797000001b667d79b80bbcc7
noncomputable def c6108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83080774799) c6108trl c6108trr
noncomputable def c6108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24583630) c6108tl c6108tr
noncomputable def c6108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b8ec05dc7712ee200140018000), (unpackWindows 7 3 5 0x19be66bcdf375e6e004c1358000), c6108t⟩
theorem c6108tll_closed : every (GhostNGram.checkLocal c6108M c6108S 2) c6108tll.values = true := by
  decide +kernel
theorem c6108tlr_closed : every (GhostNGram.checkLocal c6108M c6108S 2) c6108tlr.values = true := by
  decide +kernel
theorem c6108tl_closed : every (GhostNGram.checkLocal c6108M c6108S 2) c6108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113551341) c6108tll c6108tlr (by decide +kernel) c6108tll_closed c6108tlr_closed
theorem c6108trl_closed : every (GhostNGram.checkLocal c6108M c6108S 2) c6108trl.values = true := by
  decide +kernel
theorem c6108trr_closed : every (GhostNGram.checkLocal c6108M c6108S 2) c6108trr.values = true := by
  decide +kernel
theorem c6108tr_closed : every (GhostNGram.checkLocal c6108M c6108S 2) c6108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83080774799) c6108trl c6108trr (by decide +kernel) c6108trl_closed c6108trr_closed
theorem c6108t_closed : every (GhostNGram.checkLocal c6108M c6108S 2) c6108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24583630) c6108tl c6108tr (by decide +kernel) c6108tl_closed c6108tr_closed
noncomputable def c6108 : VerifiedNonhalting4 := ⟨c6108M,
  GhostNGram.check_neverHalts c6108M c6108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6108t_closed)⟩
noncomputable def c6109M : Machine 4 := unpackMachine4 15422679597
noncomputable def c6109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3f33fbcfe0ffccfdf3f7c3100c0cfc03c43f2
noncomputable def c6109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6109t⟩
theorem c6109t_closed : every (GhostNGram.checkLocal c6109M c6109S 1) c6109t.values = true := by
  decide +kernel
noncomputable def c6109 : VerifiedNonhalting4 := ⟨c6109M,
  GhostNGram.check_neverHalts c6109M c6109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6109t_closed)⟩
noncomputable def c6110M : Machine 4 := unpackMachine4 15617895597
noncomputable def c6110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f233f4ffd0f0cffc03c4cfc00c00fc0ff0c3d
noncomputable def c6110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6110t⟩
theorem c6110t_closed : every (GhostNGram.checkLocal c6110M c6110S 1) c6110t.values = true := by
  decide +kernel
noncomputable def c6110 : VerifiedNonhalting4 := ⟨c6110M,
  GhostNGram.check_neverHalts c6110M c6110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6110t_closed)⟩
noncomputable def c6111M : Machine 4 := unpackMachine4 16257895597
noncomputable def c6111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fc8ffdfff43f333f40f1f0f43fc00c0cfc3ff3cfd
noncomputable def c6111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6111t⟩
theorem c6111t_closed : every (GhostNGram.checkLocal c6111M c6111S 1) c6111t.values = true := by
  decide +kernel
noncomputable def c6111 : VerifiedNonhalting4 := ⟨c6111M,
  GhostNGram.check_neverHalts c6111M c6111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6111t_closed)⟩
noncomputable def c6112M : Machine 4 := unpackMachine4 17028967597
noncomputable def c6112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330c3ff0fc8cce030f33c33f303c00c03300cf00f1
noncomputable def c6112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c6112t⟩
theorem c6112t_closed : every (GhostNGram.checkLocal c6112M c6112S 1) c6112t.values = true := by
  decide +kernel
noncomputable def c6112 : VerifiedNonhalting4 := ⟨c6112M,
  GhostNGram.check_neverHalts c6112M c6112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6112t_closed)⟩
noncomputable def c6113M : Machine 4 := unpackMachine4 17156967597
noncomputable def c6113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfccff303c00c00f00fc30fc
noncomputable def c6113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccc33f0ccce0fc43f20c38fce
noncomputable def c6113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c6113tl c6113tr
noncomputable def c6113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6113t⟩
theorem c6113tl_closed : every (GhostNGram.checkLocal c6113M c6113S 1) c6113tl.values = true := by
  decide +kernel
theorem c6113tr_closed : every (GhostNGram.checkLocal c6113M c6113S 1) c6113tr.values = true := by
  decide +kernel
theorem c6113t_closed : every (GhostNGram.checkLocal c6113M c6113S 1) c6113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c6113tl c6113tr (by decide +kernel) c6113tl_closed c6113tr_closed
noncomputable def c6113 : VerifiedNonhalting4 := ⟨c6113M,
  GhostNGram.check_neverHalts c6113M c6113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6113t_closed)⟩
noncomputable def c6114M : Machine 4 := unpackMachine4 17220967597
noncomputable def c6114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f0cfcccf3f3c03f33f0c0f333000c3030c3c3c3c
noncomputable def c6114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbcf13fc7ff1fff00f10ff33fc3ff0cf1
noncomputable def c6114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c6114tll c6114tlr
noncomputable def c6114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ccc33f3bfce000cccef33bc0e3fcbff2fc383ce
noncomputable def c6114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0cfcf3f0f0cfc3ff0ff3f
noncomputable def c6114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c6114trl c6114trr
noncomputable def c6114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6114tl c6114tr
noncomputable def c6114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6114t⟩
theorem c6114tll_closed : every (GhostNGram.checkLocal c6114M c6114S 1) c6114tll.values = true := by
  decide +kernel
theorem c6114tlr_closed : every (GhostNGram.checkLocal c6114M c6114S 1) c6114tlr.values = true := by
  decide +kernel
theorem c6114tl_closed : every (GhostNGram.checkLocal c6114M c6114S 1) c6114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c6114tll c6114tlr (by decide +kernel) c6114tll_closed c6114tlr_closed
theorem c6114trl_closed : every (GhostNGram.checkLocal c6114M c6114S 1) c6114trl.values = true := by
  decide +kernel
theorem c6114trr_closed : every (GhostNGram.checkLocal c6114M c6114S 1) c6114trr.values = true := by
  decide +kernel
theorem c6114tr_closed : every (GhostNGram.checkLocal c6114M c6114S 1) c6114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c6114trl c6114trr (by decide +kernel) c6114trl_closed c6114trr_closed
theorem c6114t_closed : every (GhostNGram.checkLocal c6114M c6114S 1) c6114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6114tl c6114tr (by decide +kernel) c6114tl_closed c6114tr_closed
noncomputable def c6114 : VerifiedNonhalting4 := ⟨c6114M,
  GhostNGram.check_neverHalts c6114M c6114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6114t_closed)⟩
noncomputable def c6115M : Machine 4 := unpackMachine4 17668967597
noncomputable def c6115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff30fc00c03f0c0f0cfc
noncomputable def c6115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f33fccfce0fc43f23338cf3
noncomputable def c6115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c6115tl c6115tr
noncomputable def c6115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6115t⟩
theorem c6115tl_closed : every (GhostNGram.checkLocal c6115M c6115S 1) c6115tl.values = true := by
  decide +kernel
theorem c6115tr_closed : every (GhostNGram.checkLocal c6115M c6115S 1) c6115tr.values = true := by
  decide +kernel
theorem c6115t_closed : every (GhostNGram.checkLocal c6115M c6115S 1) c6115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c6115tl c6115tr (by decide +kernel) c6115tl_closed c6115tr_closed
noncomputable def c6115 : VerifiedNonhalting4 := ⟨c6115M,
  GhostNGram.check_neverHalts c6115M c6115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6115t_closed)⟩
noncomputable def c6116M : Machine 4 := unpackMachine4 16648175597
noncomputable def c6116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcceffc8cce0fff3f2c0343f203c403033f3cfcc3c4ff2
noncomputable def c6116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6116t⟩
theorem c6116t_closed : every (GhostNGram.checkLocal c6116M c6116S 1) c6116t.values = true := by
  decide +kernel
noncomputable def c6116 : VerifiedNonhalting4 := ⟨c6116M,
  GhostNGram.check_neverHalts c6116M c6116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6116t_closed)⟩
noncomputable def c6117M : Machine 4 := unpackMachine4 16648215597
noncomputable def c6117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0fff30d03343f233f00f100c0c300cc300d
noncomputable def c6117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c6117t⟩
theorem c6117t_closed : every (GhostNGram.checkLocal c6117M c6117S 1) c6117t.values = true := by
  decide +kernel
noncomputable def c6117 : VerifiedNonhalting4 := ⟨c6117M,
  GhostNGram.check_neverHalts c6117M c6117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6117t_closed)⟩
noncomputable def c6118M : Machine 4 := unpackMachine4 16648295597
noncomputable def c6118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccce3f3b3fdc3f43fd0fc83f13ff00f13fc003033c03f033f303d
noncomputable def c6118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6118t⟩
theorem c6118t_closed : every (GhostNGram.checkLocal c6118M c6118S 1) c6118t.values = true := by
  decide +kernel
noncomputable def c6118 : VerifiedNonhalting4 := ⟨c6118M,
  GhostNGram.check_neverHalts c6118M c6118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6118t_closed)⟩
noncomputable def c6119M : Machine 4 := unpackMachine4 16651415597
noncomputable def c6119tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x5cc003519282973000d464a173130000090c0001c00033c50000765e0cf1400001465e0c000000799783000000000000c00c287000003005cc1c00000c0102930000090c
noncomputable def c6119tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2041e65e64a005cc7997992829731e65e64a0c5cc7997992802041465e64a0a8105197992801731465e64a0a5cc5197992831731465e64a0c81051979928
noncomputable def c6119tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 217479967480104) c6119tllll c6119tlllr
noncomputable def c6119tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5de65e64c0c2975197993040a5d465e64c173175197993040a5c00d464c173170035193032041e65e64a000170035193030a5c00d464c0001751979930
noncomputable def c6119tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x40a4de65e25910293519789645cc4d465e2590c2937997896440a4c00d4259173130035096440a5de65e64c173177997993030a4c00d42590c29351978964
noncomputable def c6119tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 213955835828528) c6119tllrl c6119tllrr
noncomputable def c6119tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184788712921384) c6119tlll c6119tllr
noncomputable def c6119tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc5cc0000d41d0005c35196cc5730a0000d41d0173000035074a5cc0000d41d5cc7597993db000000000c5010007597993db0c29d65e64f6c40a7597993db0000065e0c501
noncomputable def c6119tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5cc8197996d04002065e65b4130a8197996d0502a065e65b4130a5d97996cc5029765e65b3140a5c35196cc573170d465b310005d97996cc5731765e65b31
noncomputable def c6119tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 213954018564913) c6119tlrll c6119tlrlr
noncomputable def c6119tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2973197997975730a65e65e5d810299799797405cc65e65e5d2973035197974c5cc0d465e5d5cc2835197976040a0d465e5d0173035197974000065e65e5d
noncomputable def c6119tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5cc5c0000309805cc51978a0e01731e65e2839029700000c260000000c51c080000783147025cc2800001c08a5cc000007023173000001c0805cc00000a0e
noncomputable def c6119tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 217481673596509) c6119tlrrl c6119tlrrr
noncomputable def c6119tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 222715485) c6119tlrl c6119tlrr
noncomputable def c6119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408002458257764) c6119tll c6119tlr
noncomputable def c6119trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1765e0cc3e0005d979930f9029779978c265cc5de65e309800170000cc3e40a5d465e3099731751978c2640a5c00d43099731700350c2630a5d465e3098c29779978c26
noncomputable def c6119trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x29731465b8179730a5196e05e81029465b817805cc5196e05e2973000034d48c5cc0000d35240a5d979930f9731765e64c3e8102800034d4800005196e05e
noncomputable def c6119trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 213955505441854) c6119trlll c6119trllr
noncomputable def c6119trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1731465e2998081000350a662a04000d42998c81000350a6601731e65b8178a5cc7996e05e00001e65b8179730a7996e05e81029e65b8178c5cc7996e05e
noncomputable def c6119trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x32041e65e2998c5cc79978a6602041e65e2998a81079978a6632041465e299805cc79978a6631731465e2998081051978a662a041465e2998a5cc79978a66
noncomputable def c6119trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182296960797286) c6119trlrl c6119trlrr
noncomputable def c6119trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 217481332842590) c6119trll c6119trlr
noncomputable def c6119trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2973035194de9732065e6506e5cc2835194dea040a0d46537a00081979941b8c2a065e6506e30a80351941b902a00d46506e5cc80351941b902a065e6506e
noncomputable def c6119trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x31731e65b760a040a7996dd8201731e65b7608a5cc7996dd823173197994de800007996dd825cc2997994dea040a65e6537a2973197994de9730a7996dd82
noncomputable def c6119trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 217480186712954) c6119trrll c6119trrlr
noncomputable def c6119trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x3173035095d3e040a0d42574f0173035095d3ca5cc0d42574f2973000095d3cc5cc0002574f00001e0cf5c7e040a0002574f0173000095d3d730a0d42574f
noncomputable def c6119trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x31731e64f5dde040a7993d77701731e64f5ddca5cc7993d7773173197895d3c00007993d7778102997895d3c05cc65e2574f2973197895d3d730a7993d777
noncomputable def c6119trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407963472910159) c6119trrrl c6119trrrr
noncomputable def c6119trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3397407) c6119trrl c6119trrr
noncomputable def c6119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 137661665390) c6119trl c6119trr
noncomputable def c6119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 213953799326758) c6119tl c6119tr
noncomputable def c6119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x79979465e65e6435190035197830000c0000), (unpackWindows 17 3 6 0x1732040a80c2a000081731740a5cc2970005cc8102a040081031730a5cc01732040a5cc280000), c6119t⟩
theorem c6119tllll_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tllll.values = true := by
  decide +kernel
theorem c6119tlllr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tlllr.values = true := by
  decide +kernel
theorem c6119tlll_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 217479967480104) c6119tllll c6119tlllr (by decide +kernel) c6119tllll_closed c6119tlllr_closed
theorem c6119tllrl_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tllrl.values = true := by
  decide +kernel
theorem c6119tllrr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tllrr.values = true := by
  decide +kernel
theorem c6119tllr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 213955835828528) c6119tllrl c6119tllrr (by decide +kernel) c6119tllrl_closed c6119tllrr_closed
theorem c6119tll_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184788712921384) c6119tlll c6119tllr (by decide +kernel) c6119tlll_closed c6119tllr_closed
theorem c6119tlrll_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tlrll.values = true := by
  decide +kernel
theorem c6119tlrlr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tlrlr.values = true := by
  decide +kernel
theorem c6119tlrl_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 213954018564913) c6119tlrll c6119tlrlr (by decide +kernel) c6119tlrll_closed c6119tlrlr_closed
theorem c6119tlrrl_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tlrrl.values = true := by
  decide +kernel
theorem c6119tlrrr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tlrrr.values = true := by
  decide +kernel
theorem c6119tlrr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 217481673596509) c6119tlrrl c6119tlrrr (by decide +kernel) c6119tlrrl_closed c6119tlrrr_closed
theorem c6119tlr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 222715485) c6119tlrl c6119tlrr (by decide +kernel) c6119tlrl_closed c6119tlrr_closed
theorem c6119tl_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408002458257764) c6119tll c6119tlr (by decide +kernel) c6119tll_closed c6119tlr_closed
theorem c6119trlll_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trlll.values = true := by
  decide +kernel
theorem c6119trllr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trllr.values = true := by
  decide +kernel
theorem c6119trll_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 213955505441854) c6119trlll c6119trllr (by decide +kernel) c6119trlll_closed c6119trllr_closed
theorem c6119trlrl_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trlrl.values = true := by
  decide +kernel
theorem c6119trlrr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trlrr.values = true := by
  decide +kernel
theorem c6119trlr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182296960797286) c6119trlrl c6119trlrr (by decide +kernel) c6119trlrl_closed c6119trlrr_closed
theorem c6119trl_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 217481332842590) c6119trll c6119trlr (by decide +kernel) c6119trll_closed c6119trlr_closed
theorem c6119trrll_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trrll.values = true := by
  decide +kernel
theorem c6119trrlr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trrlr.values = true := by
  decide +kernel
theorem c6119trrl_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 217480186712954) c6119trrll c6119trrlr (by decide +kernel) c6119trrll_closed c6119trrlr_closed
theorem c6119trrrl_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trrrl.values = true := by
  decide +kernel
theorem c6119trrrr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trrrr.values = true := by
  decide +kernel
theorem c6119trrr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407963472910159) c6119trrrl c6119trrrr (by decide +kernel) c6119trrrl_closed c6119trrrr_closed
theorem c6119trr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3397407) c6119trrl c6119trrr (by decide +kernel) c6119trrl_closed c6119trrr_closed
theorem c6119tr_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 137661665390) c6119trl c6119trr (by decide +kernel) c6119trl_closed c6119trr_closed
theorem c6119t_closed : every (GhostNGram.checkLocal c6119M c6119S 2) c6119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 213953799326758) c6119tl c6119tr (by decide +kernel) c6119tl_closed c6119tr_closed
noncomputable def c6119 : VerifiedNonhalting4 := ⟨c6119M,
  GhostNGram.check_neverHalts c6119M c6119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6119t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
