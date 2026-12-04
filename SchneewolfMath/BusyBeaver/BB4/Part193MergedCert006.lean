import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c6120M : Machine 4 := unpackMachine4 16651495597
noncomputable def c6120tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0fc030fccc3f303f0000c0303000fc0c3f0
noncomputable def c6120tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1ffff000f1c03c73ffc3cff3f3fc0fff0fffc
noncomputable def c6120tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c6120tlll c6120tllr
noncomputable def c6120tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32fffc400fdc03f73ff133fc7cff10ffc4fff1
noncomputable def c6120tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff2c3fc8cff2f3fcbc3f200fcb03f230fc80ff2
noncomputable def c6120tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c6120tlrl c6120tlrr
noncomputable def c6120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c6120tll c6120tlr
noncomputable def c6120trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ce0033b00ce3033b000e3ffcbfff200038c00e
noncomputable def c6120trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ce0cf3b33ce3cf38c3cecc33803cec0f3bc3ce
noncomputable def c6120trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c6120trll c6120trlr
noncomputable def c6120trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ff3ff3bffce00ffc3fcec3f38cfcef3f3b3fce
noncomputable def c6120trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0ffff3fff3fffccffff0ffc0fffc3fffcfff
noncomputable def c6120trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50175) c6120trrl c6120trrr
noncomputable def c6120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c6120trl c6120trr
noncomputable def c6120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c6120tl c6120tr
noncomputable def c6120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c6120t⟩
theorem c6120tlll_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tlll.values = true := by
  decide +kernel
theorem c6120tllr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tllr.values = true := by
  decide +kernel
theorem c6120tll_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c6120tlll c6120tllr (by decide +kernel) c6120tlll_closed c6120tllr_closed
theorem c6120tlrl_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tlrl.values = true := by
  decide +kernel
theorem c6120tlrr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tlrr.values = true := by
  decide +kernel
theorem c6120tlr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c6120tlrl c6120tlrr (by decide +kernel) c6120tlrl_closed c6120tlrr_closed
theorem c6120tl_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c6120tll c6120tlr (by decide +kernel) c6120tll_closed c6120tlr_closed
theorem c6120trll_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120trll.values = true := by
  decide +kernel
theorem c6120trlr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120trlr.values = true := by
  decide +kernel
theorem c6120trl_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c6120trll c6120trlr (by decide +kernel) c6120trll_closed c6120trlr_closed
theorem c6120trrl_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120trrl.values = true := by
  decide +kernel
theorem c6120trrr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120trrr.values = true := by
  decide +kernel
theorem c6120trr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50175) c6120trrl c6120trrr (by decide +kernel) c6120trrl_closed c6120trrr_closed
theorem c6120tr_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c6120trl c6120trr (by decide +kernel) c6120trl_closed c6120trr_closed
theorem c6120t_closed : every (GhostNGram.checkLocal c6120M c6120S 2) c6120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c6120tl c6120tr (by decide +kernel) c6120tl_closed c6120tr_closed
noncomputable def c6120 : VerifiedNonhalting4 := ⟨c6120M,
  GhostNGram.check_neverHalts c6120M c6120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6120t_closed)⟩
noncomputable def c6121M : Machine 4 := unpackMachine4 16654599597
noncomputable def c6121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccdf334c32f3f00f100c3c3033f30f1
noncomputable def c6121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcce3fcbff2333b03f
noncomputable def c6121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6121tl c6121tr
noncomputable def c6121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6121t⟩
theorem c6121tl_closed : every (GhostNGram.checkLocal c6121M c6121S 1) c6121tl.values = true := by
  decide +kernel
theorem c6121tr_closed : every (GhostNGram.checkLocal c6121M c6121S 1) c6121tr.values = true := by
  decide +kernel
theorem c6121t_closed : every (GhostNGram.checkLocal c6121M c6121S 1) c6121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6121tl c6121tr (by decide +kernel) c6121tl_closed c6121tr_closed
noncomputable def c6121 : VerifiedNonhalting4 := ⟨c6121M,
  GhostNGram.check_neverHalts c6121M c6121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6121t_closed)⟩
noncomputable def c6122M : Machine 4 := unpackMachine4 16654663597
noncomputable def c6122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30cb0f1f0f4cfdf3f3c3100c3c3033f00f1
noncomputable def c6122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff333bccecfc8ff2ffcb03f
noncomputable def c6122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6122tl c6122tr
noncomputable def c6122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6122t⟩
theorem c6122tl_closed : every (GhostNGram.checkLocal c6122M c6122S 1) c6122tl.values = true := by
  decide +kernel
theorem c6122tr_closed : every (GhostNGram.checkLocal c6122M c6122S 1) c6122tr.values = true := by
  decide +kernel
theorem c6122t_closed : every (GhostNGram.checkLocal c6122M c6122S 1) c6122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6122tl c6122tr (by decide +kernel) c6122tl_closed c6122tr_closed
noncomputable def c6122 : VerifiedNonhalting4 := ⟨c6122M,
  GhostNGram.check_neverHalts c6122M c6122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6122t_closed)⟩
noncomputable def c6123M : Machine 4 := unpackMachine4 16654679597
noncomputable def c6123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8cfdf3f4c32f3f00f100c3c3033f30f1
noncomputable def c6123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff33b03f3fcbff2333bc3f
noncomputable def c6123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6123tl c6123tr
noncomputable def c6123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6123t⟩
theorem c6123tl_closed : every (GhostNGram.checkLocal c6123M c6123S 1) c6123tl.values = true := by
  decide +kernel
theorem c6123tr_closed : every (GhostNGram.checkLocal c6123M c6123S 1) c6123tr.values = true := by
  decide +kernel
theorem c6123t_closed : every (GhostNGram.checkLocal c6123M c6123S 1) c6123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6123tl c6123tr (by decide +kernel) c6123tl_closed c6123tr_closed
noncomputable def c6123 : VerifiedNonhalting4 := ⟨c6123M,
  GhostNGram.check_neverHalts c6123M c6123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6123t_closed)⟩
noncomputable def c6124M : Machine 4 := unpackMachine4 16654719597
noncomputable def c6124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f4c32f3f00f100c3c3033f30f1
noncomputable def c6124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcce3fcbff2333b03f
noncomputable def c6124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6124tl c6124tr
noncomputable def c6124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6124t⟩
theorem c6124tl_closed : every (GhostNGram.checkLocal c6124M c6124S 1) c6124tl.values = true := by
  decide +kernel
theorem c6124tr_closed : every (GhostNGram.checkLocal c6124M c6124S 1) c6124tr.values = true := by
  decide +kernel
theorem c6124t_closed : every (GhostNGram.checkLocal c6124M c6124S 1) c6124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6124tl c6124tr (by decide +kernel) c6124tl_closed c6124tr_closed
noncomputable def c6124 : VerifiedNonhalting4 := ⟨c6124M,
  GhostNGram.check_neverHalts c6124M c6124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6124t_closed)⟩
noncomputable def c6125M : Machine 4 := unpackMachine4 16670623597
noncomputable def c6125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfc3cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c6125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8fcd3337ccdff3430d3c34c0d03c400df037f0d
noncomputable def c6125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c6125tll c6125tlr
noncomputable def c6125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccef338f0e303bc0efc383f23fc8cf2fcc80f2f3cbff2
noncomputable def c6125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc33f3cfcc3fff3803ff0fff3f
noncomputable def c6125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c6125trl c6125trr
noncomputable def c6125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c6125tl c6125tr
noncomputable def c6125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6125t⟩
theorem c6125tll_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125tll.values = true := by
  decide +kernel
theorem c6125tlr_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125tlr.values = true := by
  decide +kernel
theorem c6125tl_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c6125tll c6125tlr (by decide +kernel) c6125tll_closed c6125tlr_closed
theorem c6125trl_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125trl.values = true := by
  decide +kernel
theorem c6125trr_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125trr.values = true := by
  decide +kernel
theorem c6125tr_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c6125trl c6125trr (by decide +kernel) c6125trl_closed c6125trr_closed
theorem c6125t_closed : every (GhostNGram.checkLocal c6125M c6125S 1) c6125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c6125tl c6125tr (by decide +kernel) c6125tl_closed c6125tr_closed
noncomputable def c6125 : VerifiedNonhalting4 := ⟨c6125M,
  GhostNGram.check_neverHalts c6125M c6125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6125t_closed)⟩
noncomputable def c6126M : Machine 4 := unpackMachine4 16670639597
noncomputable def c6126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbccdf0c8cf233f00f100c3c30f0f0ccd
noncomputable def c6126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffff3f33ffcfff0fc33ff038cce30fcf3f
noncomputable def c6126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6126tl c6126tr
noncomputable def c6126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6126t⟩
theorem c6126tl_closed : every (GhostNGram.checkLocal c6126M c6126S 1) c6126tl.values = true := by
  decide +kernel
theorem c6126tr_closed : every (GhostNGram.checkLocal c6126M c6126S 1) c6126tr.values = true := by
  decide +kernel
theorem c6126t_closed : every (GhostNGram.checkLocal c6126M c6126S 1) c6126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6126tl c6126tr (by decide +kernel) c6126tl_closed c6126tr_closed
noncomputable def c6126 : VerifiedNonhalting4 := ⟨c6126M,
  GhostNGram.check_neverHalts c6126M c6126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6126t_closed)⟩
noncomputable def c6127M : Machine 4 := unpackMachine4 16670663597
noncomputable def c6127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf233f7cfdf0cbc3103c7c3c00c3c3033f3c3d
noncomputable def c6127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cff0ffcf3ffcfccff30ffc3ff038ccef33833f
noncomputable def c6127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6127tl c6127tr
noncomputable def c6127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6127t⟩
theorem c6127tl_closed : every (GhostNGram.checkLocal c6127M c6127S 1) c6127tl.values = true := by
  decide +kernel
theorem c6127tr_closed : every (GhostNGram.checkLocal c6127M c6127S 1) c6127tr.values = true := by
  decide +kernel
theorem c6127t_closed : every (GhostNGram.checkLocal c6127M c6127S 1) c6127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6127tl c6127tr (by decide +kernel) c6127tl_closed c6127tr_closed
noncomputable def c6127 : VerifiedNonhalting4 := ⟨c6127M,
  GhostNGram.check_neverHalts c6127M c6127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6127t_closed)⟩
noncomputable def c6128M : Machine 4 := unpackMachine4 16670695597
noncomputable def c6128tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fdfc3f7f3fc0cff0f3fc003c430fc3c3f0f03c000c3f030fc0f3f0fc
noncomputable def c6128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338f0cefcfc8f00efc03803f20cfc8f0f2fc0c830f2fc3c8f3f2
noncomputable def c6128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c6128tll c6128tlr
noncomputable def c6128trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f0ccfcf33ffccfcf03ffc0fff3ce0cf38f3ce0c0fc033f
noncomputable def c6128trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0ffffcfc30fffc3fcf3ff
noncomputable def c6128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65343) c6128trl c6128trr
noncomputable def c6128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c6128tl c6128tr
noncomputable def c6128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6128t⟩
theorem c6128tll_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128tll.values = true := by
  decide +kernel
theorem c6128tlr_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128tlr.values = true := by
  decide +kernel
theorem c6128tl_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c6128tll c6128tlr (by decide +kernel) c6128tll_closed c6128tlr_closed
theorem c6128trl_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128trl.values = true := by
  decide +kernel
theorem c6128trr_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128trr.values = true := by
  decide +kernel
theorem c6128tr_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65343) c6128trl c6128trr (by decide +kernel) c6128trl_closed c6128trr_closed
theorem c6128t_closed : every (GhostNGram.checkLocal c6128M c6128S 2) c6128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c6128tl c6128tr (by decide +kernel) c6128tl_closed c6128tr_closed
noncomputable def c6128 : VerifiedNonhalting4 := ⟨c6128M,
  GhostNGram.check_neverHalts c6128M c6128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6128t_closed)⟩
noncomputable def c6129M : Machine 4 := unpackMachine4 16670703597
noncomputable def c6129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c3c30f0f3cfc
noncomputable def c6129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc3233c8ffd33f7cfd0ff7ffd
noncomputable def c6129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c6129tll c6129tlr
noncomputable def c6129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfceff38cce3fcbff2f03bcce
noncomputable def c6129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0cfcf3ffcffcff
noncomputable def c6129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c6129trl c6129trr
noncomputable def c6129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6129tl c6129tr
noncomputable def c6129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6129t⟩
theorem c6129tll_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129tll.values = true := by
  decide +kernel
theorem c6129tlr_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129tlr.values = true := by
  decide +kernel
theorem c6129tl_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c6129tll c6129tlr (by decide +kernel) c6129tll_closed c6129tlr_closed
theorem c6129trl_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129trl.values = true := by
  decide +kernel
theorem c6129trr_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129trr.values = true := by
  decide +kernel
theorem c6129tr_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c6129trl c6129trr (by decide +kernel) c6129trl_closed c6129trr_closed
theorem c6129t_closed : every (GhostNGram.checkLocal c6129M c6129S 1) c6129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6129tl c6129tr (by decide +kernel) c6129tl_closed c6129tr_closed
noncomputable def c6129 : VerifiedNonhalting4 := ⟨c6129M,
  GhostNGram.check_neverHalts c6129M c6129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6129t_closed)⟩
noncomputable def c6130M : Machine 4 := unpackMachine4 16670711597
noncomputable def c6130tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd3c0cbf0fc003c4f0fdfc0f030fc000c3f0303c0f0f0fc
noncomputable def c6130tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33bf3f23c03bf00e00fc833f20c3c8f0f2fc3c8f3f2
noncomputable def c6130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c6130tll c6130tlr
noncomputable def c6130trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff03f00cfc333ffcf38303ffc33833ce3cf38f03f
noncomputable def c6130trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc03ff0cffcf3ff0c3fcf0ff0fcfcff3fffcfff0ff
noncomputable def c6130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3903) c6130trl c6130trr
noncomputable def c6130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c6130tl c6130tr
noncomputable def c6130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6130t⟩
theorem c6130tll_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130tll.values = true := by
  decide +kernel
theorem c6130tlr_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130tlr.values = true := by
  decide +kernel
theorem c6130tl_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c6130tll c6130tlr (by decide +kernel) c6130tll_closed c6130tlr_closed
theorem c6130trl_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130trl.values = true := by
  decide +kernel
theorem c6130trr_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130trr.values = true := by
  decide +kernel
theorem c6130tr_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3903) c6130trl c6130trr (by decide +kernel) c6130trl_closed c6130trr_closed
theorem c6130t_closed : every (GhostNGram.checkLocal c6130M c6130S 2) c6130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c6130tl c6130tr (by decide +kernel) c6130tl_closed c6130tr_closed
noncomputable def c6130 : VerifiedNonhalting4 := ⟨c6130M,
  GhostNGram.check_neverHalts c6130M c6130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6130t_closed)⟩
noncomputable def c6131M : Machine 4 := unpackMachine4 16670719597
noncomputable def c6131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc0ef0c8cf2f3c80f133f7c3c00c3c3033f3cfd
noncomputable def c6131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0cfcf3ff338c3ff0fff3f
noncomputable def c6131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c6131tl c6131tr
noncomputable def c6131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6131t⟩
theorem c6131tl_closed : every (GhostNGram.checkLocal c6131M c6131S 1) c6131tl.values = true := by
  decide +kernel
theorem c6131tr_closed : every (GhostNGram.checkLocal c6131M c6131S 1) c6131tr.values = true := by
  decide +kernel
theorem c6131t_closed : every (GhostNGram.checkLocal c6131M c6131S 1) c6131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c6131tl c6131tr (by decide +kernel) c6131tl_closed c6131tr_closed
noncomputable def c6131 : VerifiedNonhalting4 := ⟨c6131M,
  GhostNGram.check_neverHalts c6131M c6131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6131t_closed)⟩
noncomputable def c6132M : Machine 4 := unpackMachine4 16677039597
noncomputable def c6132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23337ccd33c8cfc00c3c30f0f00f1
noncomputable def c6132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfff3fcf3ff0f8cfe0cfff3f
noncomputable def c6132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6132tl c6132tr
noncomputable def c6132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6132t⟩
theorem c6132tl_closed : every (GhostNGram.checkLocal c6132M c6132S 1) c6132tl.values = true := by
  decide +kernel
theorem c6132tr_closed : every (GhostNGram.checkLocal c6132M c6132S 1) c6132tr.values = true := by
  decide +kernel
theorem c6132t_closed : every (GhostNGram.checkLocal c6132M c6132S 1) c6132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6132tl c6132tr (by decide +kernel) c6132tl_closed c6132tr_closed
noncomputable def c6132 : VerifiedNonhalting4 := ⟨c6132M,
  GhostNGram.check_neverHalts c6132M c6132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6132t_closed)⟩
noncomputable def c6133M : Machine 4 := unpackMachine4 16677095597
noncomputable def c6133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0f803f23c0f8f0fdfcff000f1fc3f433fc3c3f3f0fcfc0f00030fc0c0f03c0c3f0f3fc
noncomputable def c6133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffff0ff0c3fcf0ff3cff8f0fefc3f833fefcff803ff
noncomputable def c6133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c6133tl c6133tr
noncomputable def c6133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6133t⟩
theorem c6133tl_closed : every (GhostNGram.checkLocal c6133M c6133S 2) c6133tl.values = true := by
  decide +kernel
theorem c6133tr_closed : every (GhostNGram.checkLocal c6133M c6133S 2) c6133tr.values = true := by
  decide +kernel
theorem c6133t_closed : every (GhostNGram.checkLocal c6133M c6133S 2) c6133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c6133tl c6133tr (by decide +kernel) c6133tl_closed c6133tr_closed
noncomputable def c6133 : VerifiedNonhalting4 := ⟨c6133M,
  GhostNGram.check_neverHalts c6133M c6133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6133t_closed)⟩
noncomputable def c6134M : Machine 4 := unpackMachine4 16677119597
noncomputable def c6134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33fbcfef3fc3f233f7cfd33f0030f0c3c3c03c7c3e
noncomputable def c6134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6134t⟩
theorem c6134t_closed : every (GhostNGram.checkLocal c6134M c6134S 1) c6134t.values = true := by
  decide +kernel
noncomputable def c6134 : VerifiedNonhalting4 := ⟨c6134M,
  GhostNGram.check_neverHalts c6134M c6134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6134t_closed)⟩
noncomputable def c6135M : Machine 4 := unpackMachine4 16680215597
noncomputable def c6135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3f230f8cfef0c40f100c0c3c33f3c0d
noncomputable def c6135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6135t⟩
theorem c6135t_closed : every (GhostNGram.checkLocal c6135M c6135S 1) c6135t.values = true := by
  decide +kernel
noncomputable def c6135 : VerifiedNonhalting4 := ⟨c6135M,
  GhostNGram.check_neverHalts c6135M c6135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6135t_closed)⟩
noncomputable def c6136M : Machine 4 := unpackMachine4 16680239597
noncomputable def c6136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf23337ccdf0cbc3103c7c3c00c3c3033f3c0d
noncomputable def c6136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cff0ffcf3ffcfccff30ffc3ff0f8cfef3f833f
noncomputable def c6136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6136tl c6136tr
noncomputable def c6136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6136t⟩
theorem c6136tl_closed : every (GhostNGram.checkLocal c6136M c6136S 1) c6136tl.values = true := by
  decide +kernel
theorem c6136tr_closed : every (GhostNGram.checkLocal c6136M c6136S 1) c6136tr.values = true := by
  decide +kernel
theorem c6136t_closed : every (GhostNGram.checkLocal c6136M c6136S 1) c6136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6136tl c6136tr (by decide +kernel) c6136tl_closed c6136tr_closed
noncomputable def c6136 : VerifiedNonhalting4 := ⟨c6136M,
  GhostNGram.check_neverHalts c6136M c6136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6136t_closed)⟩
noncomputable def c6137M : Machine 4 := unpackMachine4 16680295597
noncomputable def c6137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c403033f3c3d
noncomputable def c6137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6137t⟩
theorem c6137t_closed : every (GhostNGram.checkLocal c6137M c6137S 1) c6137t.values = true := by
  decide +kernel
noncomputable def c6137 : VerifiedNonhalting4 := ⟨c6137M,
  GhostNGram.check_neverHalts c6137M c6137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6137t_closed)⟩
noncomputable def c6138M : Machine 4 := unpackMachine4 16683415597
noncomputable def c6138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f2fc3cbf0cd003c4f0cdfc0c8f33cfccf3f03c000c3f0300ccf030fc
noncomputable def c6138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcff00ffc3cfffc3fc0cff3f3fff33e0c3f8333e3c0fbf03e3ccf8f0ff
noncomputable def c6138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c6138tl c6138tr
noncomputable def c6138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c6138t⟩
theorem c6138tl_closed : every (GhostNGram.checkLocal c6138M c6138S 2) c6138tl.values = true := by
  decide +kernel
theorem c6138tr_closed : every (GhostNGram.checkLocal c6138M c6138S 2) c6138tr.values = true := by
  decide +kernel
theorem c6138t_closed : every (GhostNGram.checkLocal c6138M c6138S 2) c6138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c6138tl c6138tr (by decide +kernel) c6138tl_closed c6138tr_closed
noncomputable def c6138 : VerifiedNonhalting4 := ⟨c6138M,
  GhostNGram.check_neverHalts c6138M c6138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6138t_closed)⟩
noncomputable def c6139M : Machine 4 := unpackMachine4 16683439597
noncomputable def c6139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccdf0c8cfc00c3c30f0f00f1
noncomputable def c6139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffcfccfff3fc33f0fcbc3e33f8f3f
noncomputable def c6139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c6139tl c6139tr
noncomputable def c6139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6139t⟩
theorem c6139tl_closed : every (GhostNGram.checkLocal c6139M c6139S 1) c6139tl.values = true := by
  decide +kernel
theorem c6139tr_closed : every (GhostNGram.checkLocal c6139M c6139S 1) c6139tr.values = true := by
  decide +kernel
theorem c6139t_closed : every (GhostNGram.checkLocal c6139M c6139S 1) c6139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c6139tl c6139tr (by decide +kernel) c6139tl_closed c6139tr_closed
noncomputable def c6139 : VerifiedNonhalting4 := ⟨c6139M,
  GhostNGram.check_neverHalts c6139M c6139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6139t_closed)⟩
noncomputable def c6140M : Machine 4 := unpackMachine4 16683495597
noncomputable def c6140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc8f03e3c3f7f0fdfc0c8f3fcfcff030fc000c3f0300cff000f1
noncomputable def c6140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffc03ff03ffc3fff0cff8f3fe0c3f8f0fefc3fbf3fe
noncomputable def c6140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c6140tl c6140tr
noncomputable def c6140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6140t⟩
theorem c6140tl_closed : every (GhostNGram.checkLocal c6140M c6140S 2) c6140tl.values = true := by
  decide +kernel
theorem c6140tr_closed : every (GhostNGram.checkLocal c6140M c6140S 2) c6140tr.values = true := by
  decide +kernel
theorem c6140t_closed : every (GhostNGram.checkLocal c6140M c6140S 2) c6140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c6140tl c6140tr (by decide +kernel) c6140tl_closed c6140tr_closed
noncomputable def c6140 : VerifiedNonhalting4 := ⟨c6140M,
  GhostNGram.check_neverHalts c6140M c6140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6140t_closed)⟩
noncomputable def c6141M : Machine 4 := unpackMachine4 16683519597
noncomputable def c6141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83fff0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c6141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6141t⟩
theorem c6141t_closed : every (GhostNGram.checkLocal c6141M c6141S 1) c6141t.values = true := by
  decide +kernel
noncomputable def c6141 : VerifiedNonhalting4 := ⟨c6141M,
  GhostNGram.check_neverHalts c6141M c6141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6141t_closed)⟩
noncomputable def c6142M : Machine 4 := unpackMachine4 16686599597
noncomputable def c6142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8ccdf334c32f3f00f100c3c3033f30f1
noncomputable def c6142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff3fb03f3fcbff233fbc3f
noncomputable def c6142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6142tl c6142tr
noncomputable def c6142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6142t⟩
theorem c6142tl_closed : every (GhostNGram.checkLocal c6142M c6142S 1) c6142tl.values = true := by
  decide +kernel
theorem c6142tr_closed : every (GhostNGram.checkLocal c6142M c6142S 1) c6142tr.values = true := by
  decide +kernel
theorem c6142t_closed : every (GhostNGram.checkLocal c6142M c6142S 1) c6142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6142tl c6142tr (by decide +kernel) c6142tl_closed c6142tr_closed
noncomputable def c6142 : VerifiedNonhalting4 := ⟨c6142M,
  GhostNGram.check_neverHalts c6142M c6142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6142t_closed)⟩
noncomputable def c6143M : Machine 4 := unpackMachine4 16686663597
noncomputable def c6143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fc3ff33fbc320fcbcfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c6143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6143t⟩
theorem c6143t_closed : every (GhostNGram.checkLocal c6143M c6143S 1) c6143t.values = true := by
  decide +kernel
noncomputable def c6143 : VerifiedNonhalting4 := ⟨c6143M,
  GhostNGram.check_neverHalts c6143M c6143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6143t_closed)⟩
noncomputable def c6144M : Machine 4 := unpackMachine4 16686679597
noncomputable def c6144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f0fffc320fc8cfe03c4cfd00c3c3033f3cfd
noncomputable def c6144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6144t⟩
theorem c6144t_closed : every (GhostNGram.checkLocal c6144M c6144S 1) c6144t.values = true := by
  decide +kernel
noncomputable def c6144 : VerifiedNonhalting4 := ⟨c6144M,
  GhostNGram.check_neverHalts c6144M c6144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6144t_closed)⟩
noncomputable def c6145M : Machine 4 := unpackMachine4 16686703597
noncomputable def c6145tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c5e01cf295f178073ca5aad2000e6762f4800399d055601cf294003e6f96940000000ca05e938000180000000006016938000180000e000da5000066f9281
noncomputable def c6145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1717df37cc57c5f7cdf315717cf37cc57c5f3cdf314155df37cc5aae39be6ef62f8e6f9bbd002b9be6eb6ab88e79bbd8be239e6ef4155cf37cc5
noncomputable def c6145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2833750957) c6145tll c6145tlr
noncomputable def c6145trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaae39be5f7a2f8e6f97de8be2000df3aab88e797de8be239e5f780005f25382002a000d6da2f4800038200017cdf356ab4800038200000194e0800ae6f95b6
noncomputable def c6145trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1717df378e77c5f7cde39d717cf378e77c5f3cde39c155df378e75c5e01ce39df1780738e77c5e000123c000006da9f00017cb6a7c155cf378e7
noncomputable def c6145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91670709391) c6145trl c6145trr
noncomputable def c6145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83066069) c6145tl c6145tr
noncomputable def c6145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be473cdf379e6e01cc0018000), (unpackWindows 9 3 5 0x158be355c5f17ae2f055717a6ab48000), c6145t⟩
theorem c6145tll_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145tll.values = true := by
  decide +kernel
theorem c6145tlr_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145tlr.values = true := by
  decide +kernel
theorem c6145tl_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2833750957) c6145tll c6145tlr (by decide +kernel) c6145tll_closed c6145tlr_closed
theorem c6145trl_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145trl.values = true := by
  decide +kernel
theorem c6145trr_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145trr.values = true := by
  decide +kernel
theorem c6145tr_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91670709391) c6145trl c6145trr (by decide +kernel) c6145trl_closed c6145trr_closed
theorem c6145t_closed : every (GhostNGram.checkLocal c6145M c6145S 2) c6145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83066069) c6145tl c6145tr (by decide +kernel) c6145tl_closed c6145tr_closed
noncomputable def c6145 : VerifiedNonhalting4 := ⟨c6145M,
  GhostNGram.check_neverHalts c6145M c6145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6145t_closed)⟩
noncomputable def c6146M : Machine 4 := unpackMachine4 16686719597
noncomputable def c6146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccfef3f83fff0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c6146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6146t⟩
theorem c6146t_closed : every (GhostNGram.checkLocal c6146M c6146S 1) c6146t.values = true := by
  decide +kernel
noncomputable def c6146 : VerifiedNonhalting4 := ⟨c6146M,
  GhostNGram.check_neverHalts c6146M c6146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6146t_closed)⟩
noncomputable def c6147M : Machine 4 := unpackMachine4 16948967597
noncomputable def c6147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe0f0cffc03c4cfc00c00fc0ff03f2
noncomputable def c6147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6147t⟩
theorem c6147t_closed : every (GhostNGram.checkLocal c6147M c6147S 1) c6147t.values = true := by
  decide +kernel
noncomputable def c6147 : VerifiedNonhalting4 := ⟨c6147M,
  GhostNGram.check_neverHalts c6147M c6147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6147t_closed)⟩
noncomputable def c6148M : Machine 4 := unpackMachine4 17588967597
noncomputable def c6148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbcfe3ff83f3f0f80f10fc83fc00c0cfc3ff0cfe
noncomputable def c6148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6148t⟩
theorem c6148t_closed : every (GhostNGram.checkLocal c6148M c6148S 1) c6148t.values = true := by
  decide +kernel
noncomputable def c6148 : VerifiedNonhalting4 := ⟨c6148M,
  GhostNGram.check_neverHalts c6148M c6148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6148t_closed)⟩
noncomputable def c6149M : Machine 4 := unpackMachine4 18004967597
noncomputable def c6149tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033cccc30f000c30300cc33f0
noncomputable def c6149tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff1cff0ffcfcf30fc33f00f1
noncomputable def c6149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c6149tll c6149tlr
noncomputable def c6149trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3f00ff030f38fceff380c3
noncomputable def c6149trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c6149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c6149trl c6149trr
noncomputable def c6149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6149tl c6149tr
noncomputable def c6149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6149t⟩
theorem c6149tll_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149tll.values = true := by
  decide +kernel
theorem c6149tlr_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149tlr.values = true := by
  decide +kernel
theorem c6149tl_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c6149tll c6149tlr (by decide +kernel) c6149tll_closed c6149tlr_closed
theorem c6149trl_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149trl.values = true := by
  decide +kernel
theorem c6149trr_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149trr.values = true := by
  decide +kernel
theorem c6149tr_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c6149trl c6149trr (by decide +kernel) c6149trl_closed c6149trr_closed
theorem c6149t_closed : every (GhostNGram.checkLocal c6149M c6149S 1) c6149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6149tl c6149tr (by decide +kernel) c6149tl_closed c6149tr_closed
noncomputable def c6149 : VerifiedNonhalting4 := ⟨c6149M,
  GhostNGram.check_neverHalts c6149M c6149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6149t_closed)⟩
noncomputable def c6150M : Machine 4 := unpackMachine4 18036967597
noncomputable def c6150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f1fff00f133c4cfc0ff03f000c303003f0ffc
noncomputable def c6150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff00c3c30ff8ffefffbc3f
noncomputable def c6150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6150tl c6150tr
noncomputable def c6150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6150t⟩
theorem c6150tl_closed : every (GhostNGram.checkLocal c6150M c6150S 1) c6150tl.values = true := by
  decide +kernel
theorem c6150tr_closed : every (GhostNGram.checkLocal c6150M c6150S 1) c6150tr.values = true := by
  decide +kernel
theorem c6150t_closed : every (GhostNGram.checkLocal c6150M c6150S 1) c6150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6150tl c6150tr (by decide +kernel) c6150tl_closed c6150tr_closed
noncomputable def c6150 : VerifiedNonhalting4 := ⟨c6150M,
  GhostNGram.check_neverHalts c6150M c6150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6150t_closed)⟩
noncomputable def c6151M : Machine 4 := unpackMachine4 18049767597
noncomputable def c6151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0fffc3f0fcbc0333fc0f133c8cfc00c3c3cc0c7cf2
noncomputable def c6151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6151t⟩
theorem c6151t_closed : every (GhostNGram.checkLocal c6151M c6151S 1) c6151t.values = true := by
  decide +kernel
noncomputable def c6151 : VerifiedNonhalting4 := ⟨c6151M,
  GhostNGram.check_neverHalts c6151M c6151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6151t_closed)⟩
noncomputable def c6152M : Machine 4 := unpackMachine4 18113783597
noncomputable def c6152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2c33400d033703203c7cfc00c4c3c00c0c3033f30f1
noncomputable def c6152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0ffff2cfc8ff2f00f0ff
noncomputable def c6152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6152tl c6152tr
noncomputable def c6152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6152t⟩
theorem c6152tl_closed : every (GhostNGram.checkLocal c6152M c6152S 1) c6152tl.values = true := by
  decide +kernel
theorem c6152tr_closed : every (GhostNGram.checkLocal c6152M c6152S 1) c6152tr.values = true := by
  decide +kernel
theorem c6152t_closed : every (GhostNGram.checkLocal c6152M c6152S 1) c6152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6152tl c6152tr (by decide +kernel) c6152tl_closed c6152tr_closed
noncomputable def c6152 : VerifiedNonhalting4 := ⟨c6152M,
  GhostNGram.check_neverHalts c6152M c6152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6152t_closed)⟩
noncomputable def c6153M : Machine 4 := unpackMachine4 18113799597
noncomputable def c6153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80cdc337032f3f00f100c0c3033f30f1
noncomputable def c6153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff00ffc3fffc8c03f00ccff
noncomputable def c6153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c6153tl c6153tr
noncomputable def c6153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6153t⟩
theorem c6153tl_closed : every (GhostNGram.checkLocal c6153M c6153S 1) c6153tl.values = true := by
  decide +kernel
theorem c6153tr_closed : every (GhostNGram.checkLocal c6153M c6153S 1) c6153tr.values = true := by
  decide +kernel
theorem c6153t_closed : every (GhostNGram.checkLocal c6153M c6153S 1) c6153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c6153tl c6153tr (by decide +kernel) c6153tl_closed c6153tr_closed
noncomputable def c6153 : VerifiedNonhalting4 := ⟨c6153M,
  GhostNGram.check_neverHalts c6153M c6153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6153t_closed)⟩
noncomputable def c6154M : Machine 4 := unpackMachine4 18113839597
noncomputable def c6154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f203cb0cdc0cb0f2c3c7cfc03c4c3c00c0c3033f00cd
noncomputable def c6154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0fff0330ff303f00c3033c0c0ff
noncomputable def c6154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c6154tl c6154tr
noncomputable def c6154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6154t⟩
theorem c6154tl_closed : every (GhostNGram.checkLocal c6154M c6154S 1) c6154tl.values = true := by
  decide +kernel
theorem c6154tr_closed : every (GhostNGram.checkLocal c6154M c6154S 1) c6154tr.values = true := by
  decide +kernel
theorem c6154t_closed : every (GhostNGram.checkLocal c6154M c6154S 1) c6154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c6154tl c6154tr (by decide +kernel) c6154tl_closed c6154tr_closed
noncomputable def c6154 : VerifiedNonhalting4 := ⟨c6154M,
  GhostNGram.check_neverHalts c6154M c6154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6154t_closed)⟩
noncomputable def c6155M : Machine 4 := unpackMachine4 18113855597
noncomputable def c6155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f203f70fdc0cbcfc03c4c3c00c0c3033f30f1
noncomputable def c6155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3fffcbc03f0fccff
noncomputable def c6155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c6155tl c6155tr
noncomputable def c6155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6155t⟩
theorem c6155tl_closed : every (GhostNGram.checkLocal c6155M c6155S 1) c6155tl.values = true := by
  decide +kernel
theorem c6155tr_closed : every (GhostNGram.checkLocal c6155M c6155S 1) c6155tr.values = true := by
  decide +kernel
theorem c6155t_closed : every (GhostNGram.checkLocal c6155M c6155S 1) c6155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c6155tl c6155tr (by decide +kernel) c6155tl_closed c6155tr_closed
noncomputable def c6155 : VerifiedNonhalting4 := ⟨c6155M,
  GhostNGram.check_neverHalts c6155M c6155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6155t_closed)⟩
noncomputable def c6156M : Machine 4 := unpackMachine4 18113879597
noncomputable def c6156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80fdc3f7032f3f00f100c0c3033f30f1
noncomputable def c6156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccffffcbc0330ffcff
noncomputable def c6156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c6156tl c6156tr
noncomputable def c6156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6156t⟩
theorem c6156tl_closed : every (GhostNGram.checkLocal c6156M c6156S 1) c6156tl.values = true := by
  decide +kernel
theorem c6156tr_closed : every (GhostNGram.checkLocal c6156M c6156S 1) c6156tr.values = true := by
  decide +kernel
theorem c6156t_closed : every (GhostNGram.checkLocal c6156M c6156S 1) c6156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c6156tl c6156tr (by decide +kernel) c6156tl_closed c6156tr_closed
noncomputable def c6156 : VerifiedNonhalting4 := ⟨c6156M,
  GhostNGram.check_neverHalts c6156M c6156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6156t_closed)⟩
noncomputable def c6157M : Machine 4 := unpackMachine4 18113895597
noncomputable def c6157tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d6cefbcc48f5b3bef31000acefbcb45c573bef311b15cefbcc4ab5601cee817158073ba0000000006016838000180000e000de51b158073ba0
noncomputable def c6157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ad580004035c56000100dab400003828ad00000e080000065382055a39df6b62b88e77dad0000000ca05ab4000399d8ad0000e677ad88e77dad
noncomputable def c6157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112111353028) c6157tll c6157tlr
noncomputable def c6157trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bdedf79eb7002a000dafdb1edf79eb7077b7de7ade3dedf79eb7eb637de7abc00edf79eb78ae2000163c000006fa9f8ae37de7abd71edf79eb7
noncomputable def c6157trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23d68e778efef5a39de3be3decefb6e7ef7b3bedb9c1d68e778ef5c7b3bedb9db1ecefb6e700017de7b5fad880735df003b3bedb9c1decefb6e7
noncomputable def c6157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861197248719) c6157trl c6157trr
noncomputable def c6157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91939145103) c6157tl c6157tr
noncomputable def c6157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4efb1cee01cc0018000), (unpackWindows 19 3 5 0x1def63de83bd6c7ab8f400e8015eb6315c7bd6c7ad075a0ab5b15ae2bab5715a1ab40000), c6157t⟩
theorem c6157tll_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157tll.values = true := by
  decide +kernel
theorem c6157tlr_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157tlr.values = true := by
  decide +kernel
theorem c6157tl_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112111353028) c6157tll c6157tlr (by decide +kernel) c6157tll_closed c6157tlr_closed
theorem c6157trl_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157trl.values = true := by
  decide +kernel
theorem c6157trr_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157trr.values = true := by
  decide +kernel
theorem c6157tr_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861197248719) c6157trl c6157trr (by decide +kernel) c6157trl_closed c6157trr_closed
theorem c6157t_closed : every (GhostNGram.checkLocal c6157M c6157S 2) c6157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91939145103) c6157tl c6157tr (by decide +kernel) c6157tl_closed c6157tr_closed
noncomputable def c6157 : VerifiedNonhalting4 := ⟨c6157M,
  GhostNGram.check_neverHalts c6157M c6157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6157t_closed)⟩
noncomputable def c6158M : Machine 4 := unpackMachine4 18113911597
noncomputable def c6158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80fdc3f7032f3f00f100c0c3033f30f1
noncomputable def c6158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff3fcbff2f00fcff
noncomputable def c6158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c6158tl c6158tr
noncomputable def c6158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6158t⟩
theorem c6158tl_closed : every (GhostNGram.checkLocal c6158M c6158S 1) c6158tl.values = true := by
  decide +kernel
theorem c6158tr_closed : every (GhostNGram.checkLocal c6158M c6158S 1) c6158tr.values = true := by
  decide +kernel
theorem c6158t_closed : every (GhostNGram.checkLocal c6158M c6158S 1) c6158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c6158tl c6158tr (by decide +kernel) c6158tl_closed c6158tr_closed
noncomputable def c6158 : VerifiedNonhalting4 := ⟨c6158M,
  GhostNGram.check_neverHalts c6158M c6158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6158t_closed)⟩
noncomputable def c6159M : Machine 4 := unpackMachine4 18305767597
noncomputable def c6159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0ffc0ff30ffc3f33fc0f10fcbc3c00c0c3c33f3c03
noncomputable def c6159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6159t⟩
theorem c6159t_closed : every (GhostNGram.checkLocal c6159M c6159S 1) c6159t.values = true := by
  decide +kernel
noncomputable def c6159 : VerifiedNonhalting4 := ⟨c6159M,
  GhostNGram.check_neverHalts c6159M c6159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6159t_closed)⟩
noncomputable def c6160M : Machine 4 := unpackMachine4 18369815597
noncomputable def c6160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d03cbc0d03c4c0d3c34f3c33f0c3c00c003cf0f0331
noncomputable def c6160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fc3fffcfc0ff33fcc3ff0fc0c3f00ff03f30cf3f
noncomputable def c6160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6160tl c6160tr
noncomputable def c6160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c6160t⟩
theorem c6160tl_closed : every (GhostNGram.checkLocal c6160M c6160S 1) c6160tl.values = true := by
  decide +kernel
theorem c6160tr_closed : every (GhostNGram.checkLocal c6160M c6160S 1) c6160tr.values = true := by
  decide +kernel
theorem c6160t_closed : every (GhostNGram.checkLocal c6160M c6160S 1) c6160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6160tl c6160tr (by decide +kernel) c6160tl_closed c6160tr_closed
noncomputable def c6160 : VerifiedNonhalting4 := ⟨c6160M,
  GhostNGram.check_neverHalts c6160M c6160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6160t_closed)⟩
noncomputable def c6161M : Machine 4 := unpackMachine4 18369823597
noncomputable def c6161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc0ff33fcc3f0fcbc03f0ffc0d0034c0d00c403030f0cfc03c40f2
noncomputable def c6161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6161t⟩
theorem c6161t_closed : every (GhostNGram.checkLocal c6161M c6161S 1) c6161t.values = true := by
  decide +kernel
noncomputable def c6161 : VerifiedNonhalting4 := ⟨c6161M,
  GhostNGram.check_neverHalts c6161M c6161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6161t_closed)⟩
noncomputable def c6162M : Machine 4 := unpackMachine4 18369839597
noncomputable def c6162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20034c0df03403100c0c3c33f00f1
noncomputable def c6162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fc0ff33fc03f000cc03f00cc3f
noncomputable def c6162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6162tl c6162tr
noncomputable def c6162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6162t⟩
theorem c6162tl_closed : every (GhostNGram.checkLocal c6162M c6162S 1) c6162tl.values = true := by
  decide +kernel
theorem c6162tr_closed : every (GhostNGram.checkLocal c6162M c6162S 1) c6162tr.values = true := by
  decide +kernel
theorem c6162t_closed : every (GhostNGram.checkLocal c6162M c6162S 1) c6162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6162tl c6162tr (by decide +kernel) c6162tl_closed c6162tr_closed
noncomputable def c6162 : VerifiedNonhalting4 := ⟨c6162M,
  GhostNGram.check_neverHalts c6162M c6162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6162t_closed)⟩
noncomputable def c6163M : Machine 4 := unpackMachine4 18369895597
noncomputable def c6163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2fcf40f2f0f40f130f4f3d3ff0cfcf3f0f3c00c0c3c03f0331
noncomputable def c6163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0fc3c3fc0fcc3ff0ff3f
noncomputable def c6163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c6163tl c6163tr
noncomputable def c6163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6163t⟩
theorem c6163tl_closed : every (GhostNGram.checkLocal c6163M c6163S 1) c6163tl.values = true := by
  decide +kernel
theorem c6163tr_closed : every (GhostNGram.checkLocal c6163M c6163S 1) c6163tr.values = true := by
  decide +kernel
theorem c6163t_closed : every (GhostNGram.checkLocal c6163M c6163S 1) c6163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c6163tl c6163tr (by decide +kernel) c6163tl_closed c6163tr_closed
noncomputable def c6163 : VerifiedNonhalting4 := ⟨c6163M,
  GhostNGram.check_neverHalts c6163M c6163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6163t_closed)⟩
noncomputable def c6164M : Machine 4 := unpackMachine4 18369903597
noncomputable def c6164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd03c43f100c0cfc3ff0c3d
noncomputable def c6164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff00fc3f3ff7ffd0fc8cff
noncomputable def c6164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c6164tl c6164tr
noncomputable def c6164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6164t⟩
theorem c6164tl_closed : every (GhostNGram.checkLocal c6164M c6164S 1) c6164tl.values = true := by
  decide +kernel
theorem c6164tr_closed : every (GhostNGram.checkLocal c6164M c6164S 1) c6164tr.values = true := by
  decide +kernel
theorem c6164t_closed : every (GhostNGram.checkLocal c6164M c6164S 1) c6164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c6164tl c6164tr (by decide +kernel) c6164tl_closed c6164tr_closed
noncomputable def c6164 : VerifiedNonhalting4 := ⟨c6164M,
  GhostNGram.check_neverHalts c6164M c6164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6164t_closed)⟩
noncomputable def c6165M : Machine 4 := unpackMachine4 18369919597
noncomputable def c6165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0ffc0ff30ffc3f33ffc3d0fc80f100c0cfc30f7c03
noncomputable def c6165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6165t⟩
theorem c6165t_closed : every (GhostNGram.checkLocal c6165M c6165S 1) c6165t.values = true := by
  decide +kernel
noncomputable def c6165 : VerifiedNonhalting4 := ⟨c6165M,
  GhostNGram.check_neverHalts c6165M c6165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6165t_closed)⟩
noncomputable def c6166M : Machine 4 := unpackMachine4 18436967597
noncomputable def c6166tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x30fbbef416dc3eefbd05b700bbef4011c5df77cc00300bbef422dc02efbd0000f77ddf31abc00177cc0470005df316dc0000ba00000000060000380037948b700002e81abc5df77cc
noncomputable def c6166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x116ddf4c2e5b560bcf0d81168008c2e0000fbcce09ab68008c2e6adb77d30b9ab6ddf79e1045b77de78411680179e10000000ca05ab680179e1000177de7840000065382
noncomputable def c6166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2395584003024) c6166tll c6166tlr
noncomputable def c6166trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d580176bf8b56005dafc0003eef89f045a000163c000006f89f0022000dafc0005df4c465b56000100e2d5bef3c3600220bcf0d96d5bef3c360022fbcf0da2d58000403
noncomputable def c6166trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22d5beefa630022fbbe98c00882efa635b560bbe98e2d582efa635b56fbbe98c11682ef5df6adafbbd77dab680005df8b5777ddafc008ddf76bf6ada0bbd77c116beef5df
noncomputable def c6166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569237989055) c6166trl c6166trr
noncomputable def c6166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2393776274486) c6166tl c6166tr
noncomputable def c6166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2efb80177dde0bbc0018000), (unpackWindows 6 3 5 0x8822d6adb16ad6d58000), c6166t⟩
theorem c6166tll_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166tll.values = true := by
  decide +kernel
theorem c6166tlr_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166tlr.values = true := by
  decide +kernel
theorem c6166tl_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2395584003024) c6166tll c6166tlr (by decide +kernel) c6166tll_closed c6166tlr_closed
theorem c6166trl_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166trl.values = true := by
  decide +kernel
theorem c6166trr_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166trr.values = true := by
  decide +kernel
theorem c6166tr_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569237989055) c6166trl c6166trr (by decide +kernel) c6166trl_closed c6166trr_closed
theorem c6166t_closed : every (GhostNGram.checkLocal c6166M c6166S 2) c6166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2393776274486) c6166tl c6166tr (by decide +kernel) c6166tl_closed c6166tr_closed
noncomputable def c6166 : VerifiedNonhalting4 := ⟨c6166M,
  GhostNGram.check_neverHalts c6166M c6166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6166t_closed)⟩
noncomputable def c6167M : Machine 4 := unpackMachine4 18484967597
noncomputable def c6167t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffc00cf03f0c3fc03f2000c030fc003c4f03e
noncomputable def c6167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c6167t⟩
theorem c6167t_closed : every (GhostNGram.checkLocal c6167M c6167S 2) c6167t.values = true := by
  decide +kernel
noncomputable def c6167 : VerifiedNonhalting4 := ⟨c6167M,
  GhostNGram.check_neverHalts c6167M c6167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6167t_closed)⟩
noncomputable def c6168M : Machine 4 := unpackMachine4 18494567597
noncomputable def c6168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0ffc0ff30ffc3f33fcc3ef0f80f100c0cfc0fcbc03
noncomputable def c6168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6168t⟩
theorem c6168t_closed : every (GhostNGram.checkLocal c6168M c6168S 1) c6168t.values = true := by
  decide +kernel
noncomputable def c6168 : VerifiedNonhalting4 := ⟨c6168M,
  GhostNGram.check_neverHalts c6168M c6168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6168t_closed)⟩
noncomputable def c6169M : Machine 4 := unpackMachine4 18625815597
noncomputable def c6169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c6169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334ffcfcf0cfcf3f3ffc
noncomputable def c6169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c6169tll c6169tlr
noncomputable def c6169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffcf3ffcff33ff343f2f0cc0f3
noncomputable def c6169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c6169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c6169trl c6169trr
noncomputable def c6169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c6169tl c6169tr
noncomputable def c6169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6169t⟩
theorem c6169tll_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169tll.values = true := by
  decide +kernel
theorem c6169tlr_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169tlr.values = true := by
  decide +kernel
theorem c6169tl_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c6169tll c6169tlr (by decide +kernel) c6169tll_closed c6169tlr_closed
theorem c6169trl_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169trl.values = true := by
  decide +kernel
theorem c6169trr_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169trr.values = true := by
  decide +kernel
theorem c6169tr_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c6169trl c6169trr (by decide +kernel) c6169trl_closed c6169trr_closed
theorem c6169t_closed : every (GhostNGram.checkLocal c6169M c6169S 1) c6169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c6169tl c6169tr (by decide +kernel) c6169tl_closed c6169tr_closed
noncomputable def c6169 : VerifiedNonhalting4 := ⟨c6169M,
  GhostNGram.check_neverHalts c6169M c6169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6169t_closed)⟩
noncomputable def c6170M : Machine 4 := unpackMachine4 18625823597
noncomputable def c6170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c6170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3037c0d0c340f13ff3ffc00c400d
noncomputable def c6170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c6170tll c6170tlr
noncomputable def c6170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf3ff340f23337ccd3f343f2
noncomputable def c6170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c6170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c6170trl c6170trr
noncomputable def c6170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c6170tl c6170tr
noncomputable def c6170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6170t⟩
theorem c6170tll_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170tll.values = true := by
  decide +kernel
theorem c6170tlr_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170tlr.values = true := by
  decide +kernel
theorem c6170tl_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c6170tll c6170tlr (by decide +kernel) c6170tll_closed c6170tlr_closed
theorem c6170trl_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170trl.values = true := by
  decide +kernel
theorem c6170trr_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170trr.values = true := by
  decide +kernel
theorem c6170tr_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c6170trl c6170trr (by decide +kernel) c6170trl_closed c6170trr_closed
theorem c6170t_closed : every (GhostNGram.checkLocal c6170M c6170S 1) c6170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c6170tl c6170tr (by decide +kernel) c6170tl_closed c6170tr_closed
noncomputable def c6170 : VerifiedNonhalting4 := ⟨c6170M,
  GhostNGram.check_neverHalts c6170M c6170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6170t_closed)⟩
noncomputable def c6171M : Machine 4 := unpackMachine4 18625895597
noncomputable def c6171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfff00f133f43fc00c3c3033f0ffc
noncomputable def c6171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c6171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6171tl c6171tr
noncomputable def c6171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6171t⟩
theorem c6171tl_closed : every (GhostNGram.checkLocal c6171M c6171S 1) c6171tl.values = true := by
  decide +kernel
theorem c6171tr_closed : every (GhostNGram.checkLocal c6171M c6171S 1) c6171tr.values = true := by
  decide +kernel
theorem c6171t_closed : every (GhostNGram.checkLocal c6171M c6171S 1) c6171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6171tl c6171tr (by decide +kernel) c6171tl_closed c6171tr_closed
noncomputable def c6171 : VerifiedNonhalting4 := ⟨c6171M,
  GhostNGram.check_neverHalts c6171M c6171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6171t_closed)⟩
noncomputable def c6172M : Machine 4 := unpackMachine4 18625903597
noncomputable def c6172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc4cfdf3f4ffc00c3c3033f00f1
noncomputable def c6172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffff43f2f0cccff
noncomputable def c6172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c6172tl c6172tr
noncomputable def c6172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6172t⟩
theorem c6172tl_closed : every (GhostNGram.checkLocal c6172M c6172S 1) c6172tl.values = true := by
  decide +kernel
theorem c6172tr_closed : every (GhostNGram.checkLocal c6172M c6172S 1) c6172tr.values = true := by
  decide +kernel
theorem c6172t_closed : every (GhostNGram.checkLocal c6172M c6172S 1) c6172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c6172tl c6172tr (by decide +kernel) c6172tl_closed c6172tr_closed
noncomputable def c6172 : VerifiedNonhalting4 := ⟨c6172M,
  GhostNGram.check_neverHalts c6172M c6172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6172t_closed)⟩
noncomputable def c6173M : Machine 4 := unpackMachine4 18702567597
noncomputable def c6173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff233383f2cfc8ff2f0c40f100c0cfcf3f30f1
noncomputable def c6173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff30cfc33c0ffcff
noncomputable def c6173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c6173tl c6173tr
noncomputable def c6173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6173t⟩
theorem c6173tl_closed : every (GhostNGram.checkLocal c6173M c6173S 1) c6173tl.values = true := by
  decide +kernel
theorem c6173tr_closed : every (GhostNGram.checkLocal c6173M c6173S 1) c6173tr.values = true := by
  decide +kernel
theorem c6173t_closed : every (GhostNGram.checkLocal c6173M c6173S 1) c6173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c6173tl c6173tr (by decide +kernel) c6173tl_closed c6173tr_closed
noncomputable def c6173 : VerifiedNonhalting4 := ⟨c6173M,
  GhostNGram.check_neverHalts c6173M c6173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6173t_closed)⟩
noncomputable def c6174M : Machine 4 := unpackMachine4 18724967597
noncomputable def c6174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0fffc3ff3fbc3333fc0f10fc8cfc00c3c3cf0c4cfe
noncomputable def c6174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6174t⟩
theorem c6174t_closed : every (GhostNGram.checkLocal c6174M c6174S 1) c6174t.values = true := by
  decide +kernel
noncomputable def c6174 : VerifiedNonhalting4 := ⟨c6174M,
  GhostNGram.check_neverHalts c6174M c6174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6174t_closed)⟩
noncomputable def c6175M : Machine 4 := unpackMachine4 18734567597
noncomputable def c6175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff0fffcfef0cfc3f03c43f200c0cfcf0c4cfe
noncomputable def c6175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6175t⟩
theorem c6175t_closed : every (GhostNGram.checkLocal c6175M c6175S 1) c6175t.values = true := by
  decide +kernel
noncomputable def c6175 : VerifiedNonhalting4 := ⟨c6175M,
  GhostNGram.check_neverHalts c6175M c6175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6175t_closed)⟩
noncomputable def c6176M : Machine 4 := unpackMachine4 18740967597
noncomputable def c6176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0ccf03f00fc8f0fefc3fbf3fcfc0c433fc000c030fc3cff000f1
noncomputable def c6176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c6176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c6176tl c6176tr
noncomputable def c6176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6176t⟩
theorem c6176tl_closed : every (GhostNGram.checkLocal c6176M c6176S 2) c6176tl.values = true := by
  decide +kernel
theorem c6176tr_closed : every (GhostNGram.checkLocal c6176M c6176S 2) c6176tr.values = true := by
  decide +kernel
theorem c6176t_closed : every (GhostNGram.checkLocal c6176M c6176S 2) c6176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c6176tl c6176tr (by decide +kernel) c6176tl_closed c6176tr_closed
noncomputable def c6176 : VerifiedNonhalting4 := ⟨c6176M,
  GhostNGram.check_neverHalts c6176M c6176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6176t_closed)⟩
noncomputable def c6177M : Machine 4 := unpackMachine4 18747367597
noncomputable def c6177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0fc8cfef3fbc3100c0cfc3ff00f1
noncomputable def c6177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc33f0ffcff
noncomputable def c6177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c6177tl c6177tr
noncomputable def c6177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6177t⟩
theorem c6177tl_closed : every (GhostNGram.checkLocal c6177M c6177S 1) c6177tl.values = true := by
  decide +kernel
theorem c6177tr_closed : every (GhostNGram.checkLocal c6177M c6177S 1) c6177tr.values = true := by
  decide +kernel
theorem c6177t_closed : every (GhostNGram.checkLocal c6177M c6177S 1) c6177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c6177tl c6177tr (by decide +kernel) c6177tl_closed c6177tr_closed
noncomputable def c6177 : VerifiedNonhalting4 := ⟨c6177M,
  GhostNGram.check_neverHalts c6177M c6177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6177t_closed)⟩
noncomputable def c6178M : Machine 4 := unpackMachine4 18750567597
noncomputable def c6178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff3f83f233fbc3100c0cfc03c7c33
noncomputable def c6178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6178t⟩
theorem c6178t_closed : every (GhostNGram.checkLocal c6178M c6178S 1) c6178t.values = true := by
  decide +kernel
noncomputable def c6178 : VerifiedNonhalting4 := ⟨c6178M,
  GhostNGram.check_neverHalts c6178M c6178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6178t_closed)⟩
noncomputable def c6179M : Machine 4 := unpackMachine4 18753783597
noncomputable def c6179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2f33700d3337c3203c7cfc00c4c3c00c3c3033f30f1
noncomputable def c6179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0ffff2cfc8ff2f0cf0ff
noncomputable def c6179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6179tl c6179tr
noncomputable def c6179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6179t⟩
theorem c6179tl_closed : every (GhostNGram.checkLocal c6179M c6179S 1) c6179tl.values = true := by
  decide +kernel
theorem c6179tr_closed : every (GhostNGram.checkLocal c6179M c6179S 1) c6179tr.values = true := by
  decide +kernel
theorem c6179t_closed : every (GhostNGram.checkLocal c6179M c6179S 1) c6179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6179tl c6179tr (by decide +kernel) c6179tl_closed c6179tr_closed
noncomputable def c6179 : VerifiedNonhalting4 := ⟨c6179M,
  GhostNGram.check_neverHalts c6179M c6179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6179t_closed)⟩
noncomputable def c6180M : Machine 4 := unpackMachine4 18753799597
noncomputable def c6180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8ccdf337c32f3f00f100c3c3033f30f1
noncomputable def c6180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffc0ffc3fffc8c33f0cccff
noncomputable def c6180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c6180tl c6180tr
noncomputable def c6180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6180t⟩
theorem c6180tl_closed : every (GhostNGram.checkLocal c6180M c6180S 1) c6180tl.values = true := by
  decide +kernel
theorem c6180tr_closed : every (GhostNGram.checkLocal c6180M c6180S 1) c6180tr.values = true := by
  decide +kernel
theorem c6180t_closed : every (GhostNGram.checkLocal c6180M c6180S 1) c6180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c6180tl c6180tr (by decide +kernel) c6180tl_closed c6180tr_closed
noncomputable def c6180 : VerifiedNonhalting4 := ⟨c6180M,
  GhostNGram.check_neverHalts c6180M c6180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6180t_closed)⟩
noncomputable def c6181M : Machine 4 := unpackMachine4 18753823597
noncomputable def c6181tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d671b6a3c1b59db5c8f06d67a8da3a1b59f2368e86d663b6a3c0003f39c7946d6601da3a00038003794000000006016938000180000fae71e51b59da368e8
noncomputable def c6181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb6b1b46d372dadb51b4d00331b6b8d400cdb5ce35cb6a3b46d35ab48003b1dcb5601db4940006b9c2816d67ce723c000000032810001ce70a041968edae2d
noncomputable def c6181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879563684080) c6181tll c6181tlr
noncomputable def c6181trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb6b1b6a7cb2dadb5c9f200000194e080007385382cb6a3b6a7c80005b5ce650001ae73994196ea36d55cb6bce46d34196da36d55065bc8db555ab48000382
noncomputable def c6181trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x196eb9caf3065bce72bcc00ceb9c6bf0033ce71afc196db5caf3000001bf27c000738fc9fcb6bce727cb2d58000483065a000163c00c80036bf
noncomputable def c6181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3494739823090) c6181trl c6181trr
noncomputable def c6181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3494739778381) c6181tl c6181tr
noncomputable def c6181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xe739ae72dae46da1db5c8db51b5a3600edce475c8db518da23b440018000), (unpackWindows 6 3 5 0xce5b5065b96adab48000), c6181t⟩
theorem c6181tll_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181tll.values = true := by
  decide +kernel
theorem c6181tlr_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181tlr.values = true := by
  decide +kernel
theorem c6181tl_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879563684080) c6181tll c6181tlr (by decide +kernel) c6181tll_closed c6181tlr_closed
theorem c6181trl_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181trl.values = true := by
  decide +kernel
theorem c6181trr_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181trr.values = true := by
  decide +kernel
theorem c6181tr_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3494739823090) c6181trl c6181trr (by decide +kernel) c6181trl_closed c6181trr_closed
theorem c6181t_closed : every (GhostNGram.checkLocal c6181M c6181S 2) c6181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3494739778381) c6181tl c6181tr (by decide +kernel) c6181tl_closed c6181tr_closed
noncomputable def c6181 : VerifiedNonhalting4 := ⟨c6181M,
  GhostNGram.check_neverHalts c6181M c6181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6181t_closed)⟩
noncomputable def c6182M : Machine 4 := unpackMachine4 18753855597
noncomputable def c6182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fc3fff0fc3f2f0cccfff3f40f133f7c3c00c3c3033f3c32
noncomputable def c6182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6182t⟩
theorem c6182t_closed : every (GhostNGram.checkLocal c6182M c6182S 1) c6182t.values = true := by
  decide +kernel
noncomputable def c6182 : VerifiedNonhalting4 := ⟨c6182M,
  GhostNGram.check_neverHalts c6182M c6182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6182t_closed)⟩
noncomputable def c6183M : Machine 4 := unpackMachine4 18753879597
noncomputable def c6183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fc3ff0fcbc33f0fccfdf3f4cfc00c3c3003c7c32
noncomputable def c6183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6183t⟩
theorem c6183t_closed : every (GhostNGram.checkLocal c6183M c6183S 1) c6183t.values = true := by
  decide +kernel
noncomputable def c6183 : VerifiedNonhalting4 := ⟨c6183M,
  GhostNGram.check_neverHalts c6183M c6183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6183t_closed)⟩
noncomputable def c6184M : Machine 4 := unpackMachine4 18753895597
noncomputable def c6184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcbf0333c3f7f0fdfc0c8f3fcfcff030fc000c3f0300cff000f1
noncomputable def c6184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c6184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c6184tl c6184tr
noncomputable def c6184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c6184t⟩
theorem c6184tl_closed : every (GhostNGram.checkLocal c6184M c6184S 2) c6184tl.values = true := by
  decide +kernel
theorem c6184tr_closed : every (GhostNGram.checkLocal c6184M c6184S 2) c6184tr.values = true := by
  decide +kernel
theorem c6184t_closed : every (GhostNGram.checkLocal c6184M c6184S 2) c6184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c6184tl c6184tr (by decide +kernel) c6184tl_closed c6184tr_closed
noncomputable def c6184 : VerifiedNonhalting4 := ⟨c6184M,
  GhostNGram.check_neverHalts c6184M c6184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6184t_closed)⟩
noncomputable def c6185M : Machine 4 := unpackMachine4 18753903597
noncomputable def c6185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3ff00f100c3c3033f03f1
noncomputable def c6185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0c83f2f0cccff
noncomputable def c6185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c6185tl c6185tr
noncomputable def c6185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6185t⟩
theorem c6185tl_closed : every (GhostNGram.checkLocal c6185M c6185S 1) c6185tl.values = true := by
  decide +kernel
theorem c6185tr_closed : every (GhostNGram.checkLocal c6185M c6185S 1) c6185tr.values = true := by
  decide +kernel
theorem c6185t_closed : every (GhostNGram.checkLocal c6185M c6185S 1) c6185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c6185tl c6185tr (by decide +kernel) c6185tl_closed c6185tr_closed
noncomputable def c6185 : VerifiedNonhalting4 := ⟨c6185M,
  GhostNGram.check_neverHalts c6185M c6185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6185t_closed)⟩
noncomputable def c6186M : Machine 4 := unpackMachine4 18753919597
noncomputable def c6186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c6186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6186t⟩
theorem c6186t_closed : every (GhostNGram.checkLocal c6186M c6186S 1) c6186t.values = true := by
  decide +kernel
noncomputable def c6186 : VerifiedNonhalting4 := ⟨c6186M,
  GhostNGram.check_neverHalts c6186M c6186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6186t_closed)⟩
noncomputable def c6187M : Machine 4 := unpackMachine4 18945767597
noncomputable def c6187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f2f0cfcfc00c0cfc03c7c3f
noncomputable def c6187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6187t⟩
theorem c6187t_closed : every (GhostNGram.checkLocal c6187M c6187S 1) c6187t.values = true := by
  decide +kernel
noncomputable def c6187 : VerifiedNonhalting4 := ⟨c6187M,
  GhostNGram.check_neverHalts c6187M c6187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6187t_closed)⟩
noncomputable def c6188M : Machine 4 := unpackMachine4 19009775597
noncomputable def c6188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd33340f10fc7ccdcff0cfc0ff00fc00c303cc3f0ffc
noncomputable def c6188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc3f33fcccf30fcbc33f3cfff3
noncomputable def c6188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c6188tl c6188tr
noncomputable def c6188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6188t⟩
theorem c6188tl_closed : every (GhostNGram.checkLocal c6188M c6188S 1) c6188tl.values = true := by
  decide +kernel
theorem c6188tr_closed : every (GhostNGram.checkLocal c6188M c6188S 1) c6188tr.values = true := by
  decide +kernel
theorem c6188t_closed : every (GhostNGram.checkLocal c6188M c6188S 1) c6188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c6188tl c6188tr (by decide +kernel) c6188tl_closed c6188tr_closed
noncomputable def c6188 : VerifiedNonhalting4 := ⟨c6188M,
  GhostNGram.check_neverHalts c6188M c6188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6188t_closed)⟩
noncomputable def c6189M : Machine 4 := unpackMachine4 19009815597
noncomputable def c6189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcbc333f34ccdf337fcd03c4cfc3ff0f3c00c033cfcf03f1
noncomputable def c6189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff303cfcf330fff3f
noncomputable def c6189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c6189tl c6189tr
noncomputable def c6189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6189t⟩
theorem c6189tl_closed : every (GhostNGram.checkLocal c6189M c6189S 1) c6189tl.values = true := by
  decide +kernel
theorem c6189tr_closed : every (GhostNGram.checkLocal c6189M c6189S 1) c6189tr.values = true := by
  decide +kernel
theorem c6189t_closed : every (GhostNGram.checkLocal c6189M c6189S 1) c6189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c6189tl c6189tr (by decide +kernel) c6189tl_closed c6189tr_closed
noncomputable def c6189 : VerifiedNonhalting4 := ⟨c6189M,
  GhostNGram.check_neverHalts c6189M c6189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6189t_closed)⟩
noncomputable def c6190M : Machine 4 := unpackMachine4 19009823597
noncomputable def c6190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf334f0df03430dfc3400d00c40f133f003030f0f3c3ff0c0d
noncomputable def c6190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ffccc0f20fcbc33f3ccf3f
noncomputable def c6190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c6190tl c6190tr
noncomputable def c6190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6190t⟩
theorem c6190tl_closed : every (GhostNGram.checkLocal c6190M c6190S 1) c6190tl.values = true := by
  decide +kernel
theorem c6190tr_closed : every (GhostNGram.checkLocal c6190M c6190S 1) c6190tr.values = true := by
  decide +kernel
theorem c6190t_closed : every (GhostNGram.checkLocal c6190M c6190S 1) c6190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c6190tl c6190tr (by decide +kernel) c6190tl_closed c6190tr_closed
noncomputable def c6190 : VerifiedNonhalting4 := ⟨c6190M,
  GhostNGram.check_neverHalts c6190M c6190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6190t_closed)⟩
noncomputable def c6191M : Machine 4 := unpackMachine4 19009839597
noncomputable def c6191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333fccc3f23f37fcdf0ccccdf334ffc00c0cfc03c43cd
noncomputable def c6191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc33f3cffff3f3ccff3f0fff3f
noncomputable def c6191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c6191tl c6191tr
noncomputable def c6191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6191t⟩
theorem c6191tl_closed : every (GhostNGram.checkLocal c6191M c6191S 1) c6191tl.values = true := by
  decide +kernel
theorem c6191tr_closed : every (GhostNGram.checkLocal c6191M c6191S 1) c6191tr.values = true := by
  decide +kernel
theorem c6191t_closed : every (GhostNGram.checkLocal c6191M c6191S 1) c6191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c6191tl c6191tr (by decide +kernel) c6191tl_closed c6191tr_closed
noncomputable def c6191 : VerifiedNonhalting4 := ⟨c6191M,
  GhostNGram.check_neverHalts c6191M c6191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6191t_closed)⟩
noncomputable def c6192M : Machine 4 := unpackMachine4 19009895597
noncomputable def c6192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f4ffc00c0cfc0ff3ffc
noncomputable def c6192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c6192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c6192tl c6192tr
noncomputable def c6192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6192t⟩
theorem c6192tl_closed : every (GhostNGram.checkLocal c6192M c6192S 1) c6192tl.values = true := by
  decide +kernel
theorem c6192tr_closed : every (GhostNGram.checkLocal c6192M c6192S 1) c6192tr.values = true := by
  decide +kernel
theorem c6192t_closed : every (GhostNGram.checkLocal c6192M c6192S 1) c6192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c6192tl c6192tr (by decide +kernel) c6192tl_closed c6192tr_closed
noncomputable def c6192 : VerifiedNonhalting4 := ⟨c6192M,
  GhostNGram.check_neverHalts c6192M c6192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6192t_closed)⟩
noncomputable def c6193M : Machine 4 := unpackMachine4 19009903597
noncomputable def c6193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff40f100c0cfc3ff03f1
noncomputable def c6193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fcbc33f0ffcff
noncomputable def c6193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c6193tl c6193tr
noncomputable def c6193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6193t⟩
theorem c6193tl_closed : every (GhostNGram.checkLocal c6193M c6193S 1) c6193tl.values = true := by
  decide +kernel
theorem c6193tr_closed : every (GhostNGram.checkLocal c6193M c6193S 1) c6193tr.values = true := by
  decide +kernel
theorem c6193t_closed : every (GhostNGram.checkLocal c6193M c6193S 1) c6193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c6193tl c6193tr (by decide +kernel) c6193tl_closed c6193tr_closed
noncomputable def c6193 : VerifiedNonhalting4 := ⟨c6193M,
  GhostNGram.check_neverHalts c6193M c6193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6193t_closed)⟩
noncomputable def c6194M : Machine 4 := unpackMachine4 19009919597
noncomputable def c6194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfd0fc80f100c0cfc33f7c33
noncomputable def c6194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c6194t⟩
theorem c6194t_closed : every (GhostNGram.checkLocal c6194M c6194S 1) c6194t.values = true := by
  decide +kernel
noncomputable def c6194 : VerifiedNonhalting4 := ⟨c6194M,
  GhostNGram.check_neverHalts c6194M c6194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6194t_closed)⟩
noncomputable def c6195M : Machine 4 := unpackMachine4 19092967597
noncomputable def c6195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0cfcce0fc8cce3f38cfc3ff0f3c00c033cfcf00f1
noncomputable def c6195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff303cfcf330fff3f
noncomputable def c6195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c6195tl c6195tr
noncomputable def c6195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6195t⟩
theorem c6195tl_closed : every (GhostNGram.checkLocal c6195M c6195S 1) c6195tl.values = true := by
  decide +kernel
theorem c6195tr_closed : every (GhostNGram.checkLocal c6195M c6195S 1) c6195tr.values = true := by
  decide +kernel
theorem c6195t_closed : every (GhostNGram.checkLocal c6195M c6195S 1) c6195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c6195tl c6195tr (by decide +kernel) c6195tl_closed c6195tr_closed
noncomputable def c6195 : VerifiedNonhalting4 := ⟨c6195M,
  GhostNGram.check_neverHalts c6195M c6195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6195t_closed)⟩
noncomputable def c6196M : Machine 4 := unpackMachine4 19124967597
noncomputable def c6196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80f10fc8ffc00c0cfc0ff3ffc
noncomputable def c6196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c6196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c6196tl c6196tr
noncomputable def c6196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6196t⟩
theorem c6196tl_closed : every (GhostNGram.checkLocal c6196M c6196S 1) c6196tl.values = true := by
  decide +kernel
theorem c6196tr_closed : every (GhostNGram.checkLocal c6196M c6196S 1) c6196tr.values = true := by
  decide +kernel
theorem c6196t_closed : every (GhostNGram.checkLocal c6196M c6196S 1) c6196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c6196tl c6196tr (by decide +kernel) c6196tl_closed c6196tr_closed
noncomputable def c6196 : VerifiedNonhalting4 := ⟨c6196M,
  GhostNGram.check_neverHalts c6196M c6196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6196t_closed)⟩
noncomputable def c6197M : Machine 4 := unpackMachine4 24542567597
noncomputable def c6197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc30303383ce0f0c0f103c8cfc00c0c3c3ff03f2
noncomputable def c6197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6197t⟩
theorem c6197t_closed : every (GhostNGram.checkLocal c6197M c6197S 1) c6197t.values = true := by
  decide +kernel
noncomputable def c6197 : VerifiedNonhalting4 := ⟨c6197M,
  GhostNGram.check_neverHalts c6197M c6197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6197t_closed)⟩
noncomputable def c6198M : Machine 4 := unpackMachine4 24548967597
noncomputable def c6198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0fe0ff83c33ff00f100c0c3c33f03f2
noncomputable def c6198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6198t⟩
theorem c6198t_closed : every (GhostNGram.checkLocal c6198M c6198S 1) c6198t.values = true := by
  decide +kernel
noncomputable def c6198 : VerifiedNonhalting4 := ⟨c6198M,
  GhostNGram.check_neverHalts c6198M c6198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6198t_closed)⟩
noncomputable def c6199M : Machine 4 := unpackMachine4 24558567597
noncomputable def c6199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0f0cc3f33fc3f203f8ffc00c0cfc03c43fe
noncomputable def c6199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c6199t⟩
theorem c6199t_closed : every (GhostNGram.checkLocal c6199M c6199S 1) c6199t.values = true := by
  decide +kernel
noncomputable def c6199 : VerifiedNonhalting4 := ⟨c6199M,
  GhostNGram.check_neverHalts c6199M c6199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6199t_closed)⟩
noncomputable def c6200M : Machine 4 := unpackMachine4 25089879597
noncomputable def c6200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0fc8cfd3ff4ffc00c0cfc03c43f3
noncomputable def c6200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6200t⟩
theorem c6200t_closed : every (GhostNGram.checkLocal c6200M c6200S 1) c6200t.values = true := by
  decide +kernel
noncomputable def c6200 : VerifiedNonhalting4 := ⟨c6200M,
  GhostNGram.check_neverHalts c6200M c6200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6200t_closed)⟩
noncomputable def c6201M : Machine 4 := unpackMachine4 25188967597
noncomputable def c6201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcccfe3ff8cff03c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c6201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6201t⟩
theorem c6201t_closed : every (GhostNGram.checkLocal c6201M c6201S 1) c6201t.values = true := by
  decide +kernel
noncomputable def c6201 : VerifiedNonhalting4 := ⟨c6201M,
  GhostNGram.check_neverHalts c6201M c6201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6201t_closed)⟩
noncomputable def c6202M : Machine 4 := unpackMachine4 25198567597
noncomputable def c6202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3ff83f233f8ffc00c0cfc03c43f3
noncomputable def c6202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c6202t⟩
theorem c6202t_closed : every (GhostNGram.checkLocal c6202M c6202S 1) c6202t.values = true := by
  decide +kernel
noncomputable def c6202 : VerifiedNonhalting4 := ⟨c6202M,
  GhostNGram.check_neverHalts c6202M c6202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6202t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
