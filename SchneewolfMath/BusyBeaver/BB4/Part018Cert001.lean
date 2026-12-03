import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part018
noncomputable def c138M : Machine 4 := unpackMachine4 729585427
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc04c3dfcf0cfc0004c3cf0f3f000003c00f300f3c
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc0ce333bcce00c83320cf4f3dfcf40f2
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 732785427
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce03cc03230f4f3d0cc8c3c3cf3f000003c00f300001
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 742385427
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f80010003c0030f0c3d
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 745585427
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f80010003c0030f0c3d
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 758385427
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0007cfc0ff0ffc30f3c3c0003c000f00cfc
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfef3f80f303c83f230f7c3d00c80fe
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 761585427
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f403203f80010003c0030f03c1
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 764785427
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ffcfff0001f0f0cfc0003c0030f3cfc
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccffefff80f333fbcfe00c83f203f83fe
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 10947193427
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c03230f4f3d0cc8c3c3cf3f000003c00f300001
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 5827105467
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c800dc034032f0f00010000c0030f3001
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf33cfcf300cc0f3c3cc00f
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 8387041467
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320004032f0c833c000030030f0f3c
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fff233cbcf23fc80f3
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 9667073467
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3203cc30d0000c3c0004032
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 9667089467
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c830d00c8f3c0000c3c0004332
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 9667097467
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c830d00c8f3c0000c3c0004332
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 9667105467
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c830d00c8f3c0000c3c0004332
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 9667113467
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32000400d0c34c3c0000c003c00f3c
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0f3333fff20ccbf32f3c8033
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 9667129467
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00cbc3203cc0010000cc030f033d
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 9667153467
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33cfc3203cfcf3fcf433d3cf7c3c0000c3c0004032
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 9667193467
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c833d00c8f3c0000c3c0004332
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 10953441467
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c00e0c380f303040320000c3c0007c32
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 10959841467
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30e03cc0320000c3c0007c32
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 10966241467
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3bcf2ffc80f30cc8032f0c8f3c0000c3c0007f32
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 10969441467
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3bcf2ffc80f30cc8032f0c8f3c0000c3c0007f32
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 10985441467
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0c8cc1f30403200070010000c3cf0f0c01
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccf3f3ccccffcf80f30cfb33e3cfb0f3
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 10991841467
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33cff3e03cfcf30cf8032f0cbc3c0000c3c0004f3e
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 10998241467
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf320c04032f0c8cfc3ff0c3c00000c03cf0001
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffff80f30fcc33efcfbff2f3c83f2f0fbcfe
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 11001441467
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0f3333c03ef3cbff20cf833200cbc32000400030f0f3c0307f32
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 12227049467
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323cf00010034f000000c000c00c3c
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc30f333fff20ccbf32f3c8033
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 12227065467
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000400d00c8c3c0000c003c00f3c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 12227073467
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c30cf00cccf032030cc00f300c3400010303430c00000033000c0f00032
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 12227089467
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000400d00c8c3c0000c003c00f3c
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 12227097467
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000400d00c8c3c0000c003c00f3c
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 12227105467
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000400d00c8c3c0000c003c00f3c
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 12227153467
noncomputable def c170tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4e252d480013294b520176ca52d48bddb294b5201768007d3800000000402f768000a9c00220002ab2f768007d38
noncomputable def c170tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2201bdda776352000480eed60bdda03bb582f76bb12d48bddb894b520004bb12d4805daec4b5201769dd8d48
noncomputable def c170tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100632177992) c170tlll c170tllr
noncomputable def c170tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17bca5abb505ee776aed6f7b9ddabb5002f296aed417b80fabb50001296ae94000625aba5002e03eaed6f7b80fabb5
noncomputable def c170tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2000058abdeeec6aed6eda8000382046a0000e0800bbb1abb5002f896aed417be25abb5bdef896aed417bbb1abb5
noncomputable def c170tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263045151669) c170tlrl c170tlrr
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31304613) c170tll c170tlr
noncomputable def c170trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4a5295f000003bb11ef7680077570022001dd5c17b80eec370001894920c0001dd84830000002e24ef7b80eec37
noncomputable def c170trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17bbb1295fbdef894a57c0003b1295f002eec4a57c00be25295f05ef294a57ef7bca5295f0001894a57c17be25295f
noncomputable def c170trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3164940639) c170trll c170trlr
noncomputable def c170trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17bca526eb002e03b9baef7b80ee6eb002f2949bac17b80076eb002e776257c17b9dd895fbdee776257ef7b80076eb
noncomputable def c170trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdee7761baef7bbb126eb05ee7761bac00bbb126eb002f8949bac17be2526ebbdef8949bac17bbb126eb
noncomputable def c170trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263045117675) c170trrl c170trrr
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263029127519) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77931651) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7761d89625294a403b80038000), (unpackWindows 6 3 5 0x2f7b82f7002e0046f768000), c170t⟩
theorem c170tlll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlll.values = true := by
  decide +kernel
theorem c170tllr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tllr.values = true := by
  decide +kernel
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100632177992) c170tlll c170tllr (by decide +kernel) c170tlll_closed c170tllr_closed
theorem c170tlrl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlrl.values = true := by
  decide +kernel
theorem c170tlrr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlrr.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263045151669) c170tlrl c170tlrr (by decide +kernel) c170tlrl_closed c170tlrr_closed
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31304613) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trll.values = true := by
  decide +kernel
theorem c170trlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trlr.values = true := by
  decide +kernel
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3164940639) c170trll c170trlr (by decide +kernel) c170trll_closed c170trlr_closed
theorem c170trrl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trrl.values = true := by
  decide +kernel
theorem c170trrr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trrr.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263045117675) c170trrl c170trrr (by decide +kernel) c170trrl_closed c170trrr_closed
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263029127519) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77931651) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 12227193467
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000403d00c8c3c0000c003c00f3c
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 21196641467
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333fcccef0cb00e03cc001c0043fc0000c3ccff0032
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 21206241467
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c8cf200c80010c07c320ff0f3c33f0c3c00003c00cf0ffc
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f3ff380f333fcccef33bff20fc8ff2f038fce
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 21212641467
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8032f0c83fc0000c3c3cf0001
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0f333fcccef3cbff20c38fce
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 21215841467
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff0f3c00000c030f00fc
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f2f3c83320c04032f0cbf32
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c175tll c175tlr
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcc3f0fcc03f0cfffcef338fcefc38c0ef038f0e33380f3
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 21222241467
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3233f80f30004ffcfff3c3c0000c3c0ff0032
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 21228641467
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3e33f80f300cbffc00043fc0000c3c3ff3c32
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 21238241467
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c8cfe03cc0010000c3c0ff0032
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 21244641467
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20004032f0c83fc0000c3c33f0ffc
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f30fccffe33fbcfe0ffbffe
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 21247841467
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c80010c0403233f03fc00003c030f0ffc
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff3ffbffef0f8cfef3f80f3
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 22467057467
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc032f0c80f300340cd0000c3c00043cd
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 22467089467
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccfff3c8332fccbff200c80010f34c3c00003003cf3c32
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 22467105467
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80f3f0c83cd00c8f3c0000c3c0004332
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 22467113467
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d0f34f3c000400d3300fc00000c003c00c3c
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc33303cccfff3cbff2f0c8332fcc8033
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 22467137467
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40010000c3cf0f3c01
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff33cfcf333ffc32fff4032c0c80f3
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 22467153467
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3203cc3fd0000c3c0004032
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 23759841467
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33803ce03fc803f23cfc8fff23c0c80001000c833fc00000303c0fff0f0f2
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3ffc3fff0cffc03fff0ffc0ffff03ffc03f003fc00f303f38ffce03fcc30ff
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 23766241467
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccffffcbf32f3c83cef0c800100c8c3c00003003cf0332
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 23791841467
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fe03cc0320000c3c0007c32
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 23798241467
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000430100c8cfc00003c030f0ffc
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f30fcc3fe0fcbc3ef3fbffe
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 23801441467
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fe0ff80f30f040320000c3c0007c32
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 25039841467
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x88040f88000382ae6a03b73d139ab6edcf4ae6adbb73d000480edcdc0012dbb737139a8000ccc0000000040000780008acae6a000333139a80edcf4
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e74000267eb9d000099f000076dd20c0005db74830000002de4f35c9db7d36027376df4db35c8007d360008000162809c8007d36027276df4db35cddb7d36
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3529523594114) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e6a001db9eb9a80076e7ae7403b7b7d39d36ededfae74dbb7b7c09cb6edbd7cd72dbb6f5c09c80edbd7000003b6efc00780076c7cd7203b6f5d39d00ededf
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9cddbdaebcd7376f6baf35c8013aeb027276f6baf35c9dbdaeb4e6b76ddb9eb9addb76e74e6a76ddb9eb9a9db76e7001376ddb9c09c8013aeb
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1239119591) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57596839) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2edb9db76dda03b40038000), (unpackWindows 7 3 5 0x19ae409cd7354e6a003c0048000), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3529523594114) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1239119591) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57596839) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 25062241467
noncomputable def c193tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x480edbd4cdf203b6f3137cb66dbcccdf2d9b6f3000780008ac0000000040137c800089ccdf2000227137c80edbcc
noncomputable def c193tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9bcdb3cb6be6e001f2d809b9db3cb6be6e76cf2d8002000058a000000088040f88000382be620000e0809b8007cb6
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1265032148) c193tll c193tlr
noncomputable def c193trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x49db36df001e001db1d37c80076c7cdf2001db1c000366daa7000076d520c0004db54830000002de4c00000edabf
noncomputable def c193trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe6ed9b679ef9b80ed9e7026ed9b679f37ccdb36dfcdf276cdb7c004cdb36df4df336cdb7c09b80ed9e7
noncomputable def c193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1339121415903) c193trl c193trr
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271638596790) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d99db36cda03b40038000), (unpackWindows 7 3 5 0x19be537cdf37026e003c0048000), c193t⟩
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tll.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlr.values = true := by
  decide +kernel
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1265032148) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193trl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trl.values = true := by
  decide +kernel
theorem c193trr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trr.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1339121415903) c193trl c193trr (by decide +kernel) c193trl_closed c193trr_closed
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271638596790) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 25071841467
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc0ff33c3f8f3fe3fff80001000c833fc00000303c0fff0f032
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 710305487
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d0004c01f004c3c0003000f003c3c
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc0f333ccc0e00cb032003bc0e
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 713505487
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0cc0f3303800ec03bc0ef0370013034c3c0003c000004032
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 716705487
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f333cfc0e0038c0ef0cc0323037c0df0f0000f000c3c0007032
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 726305487
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330cfc333038032003bc0e3037c3c000403c0003c0030f3c0d
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 729505487
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303ccc0e00c800ef03800d3034c3c0003c000007c0d
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 732705487
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f30038c0ef038c0df034c3c0003c000004032
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 742305487
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f330f803200fbc3e30340010037c000000c0030f3c0d
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 745505487
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d3007c013037c3c0003c0030f0001
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cfc3ec0c803e30fbc33
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 751905487
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303cfc3e00f8c3e30ccc0df034c3c0003c000004032
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 761505487
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d30340010307c0d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfcf3f0ccf3efcfbf33f0f803e30f80323337ccd0cc833e
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 22467113487
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0d00034f00d0f0f3f0c00c0f00001fcc03fc000cc03f0000000030000f00030c0
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc3c3f3ccccfc3300ccc00f33c0cc0c32000cc00cd00c34f30d000c80c33
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 3267169487
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4cfcf3f00fc0003c0030f30fc
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f0f3303fc3330f7c3d00c80f3
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 4547169487
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f3cfc0007c3c0003c0030f00fc
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf3303c0f300cb032f0cccf3
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 16067169487
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0133f3cfc0007c3c0003c0030f00fc
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cfcf330ffc33f0f4032c0c80f3
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 713577487
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f403d30f7c3d00040c10003c0030f03c1
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ce0f3bc33fff4032f3f43fd3ff400e
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 716777487
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f40010003c0030f03c1
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303383cef0cc0320ff4ffdfff400e
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 745577487
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f40010003c0030f03c1
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3fef0cc0320ff4ffdfff40fe
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 710385487
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d000700130f703c0003c0000f0c3c
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303cfcce033b0ce3338c33
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 716785487
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8c3df0f40010003c0030f3001
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccccec0380cec33bcce
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 726385487
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x4c3d0cf0f3cfcf3cc030f03000003c00fc03c3c
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0cff3303cc0ce33380323cf7f3d0ccbcce
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 732785487
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf4032f0f400130f4f3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f3cfc33333bccefcccf0efc3bc0e0038c0e0c380ce
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 742385487
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303cccfe00c80fef3f800130f4c3c0003c00f0f3c3d
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 745585487
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f303f8cfef3f8c3df0f4c3c0003c000004032
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 8428641567
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff203cbcf20cc8032f0cbf323ff3f3c33f033c0000c3c3cf0001
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf0fcfffe03ccccf0ff8cfef3fbf3ef0f8f3e03f8ffe
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 21228641567
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230f800100cbc320ff0ffc0000c3c33f3ffc
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f30fcccff0ff8ffe03f8cfef3fbffe
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 22502241587
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe03cc3c10000c3c0004032
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 11011089387
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3003c03300cb03203ccc013034c0c000000c0007c0d
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 21251089387
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d30343013c07c0d000430c3c3000c00000c03030c01
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff300fccf300cc0f30fcf33203cb032f3340320ccb0f2
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 23811089387
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d3337c0d3c04c0d3c34f0c0004c0c000000c0c30c01
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc03f03cccf30fcc0f2c3c833200cb032ccc8033
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 25091089387
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf300fc03300cb03203ccc013034c0c000000c0007c0d
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 783889547
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf003cc0f0c3c0c0330000030003000f00
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d330400dc0340c1c004c013c070c1
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb0320ccb332c337ccd3c37f0d0334032
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cf0f333cc033c03830ecc38333
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 815889547
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3c0cf303cfc0003c30f0300cc00c000003000f000f00
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30400d03070c13304c01f0040013cf3f3cc007f01
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f334032c0c80cdc334f0d3037c0dfc34ccd
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3c3cccf3f3ccc333ccc33e00fb03eccf80f3
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 8479905207
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3003c0330038c0e03cfc0d00c8c0100000013037032
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 14879905207
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cccf3303b0320038033f03400d30340010000c003004032
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 21279905207
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0323334f0dfc37ccd30343013c0400100000c03007c0d
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff300fccf300cc0f30fccc0e0c3b0f2ccc80f20038f0e
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 22566313207
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3307cc10304f01fc070c13004001c004f000000c003303c01
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8ccd03370cdf33730d3c37c0dc034c0d0c37f0d
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330cccc33f0cf33300cc33eccf803ecccb0f2c0fb033
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f30ffc3fccffff300ffcf3c3cccf33fcf03f
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 8451145287
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3203ccc3d000030c0004032
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 8451145327
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c8f3d00c8001000030c30f4332
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 8451145347
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c8f3d00c8001000030c30f4332
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 8451145367
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c8f3d00c8001000030c30f4332
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 8451145427
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c3d0cf4f3d3f0033c00003003300001
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3333c3cff3c8ff20ccbf3233cbff2
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 8451145467
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323cf4032f0c800100003000cf0c3d
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fff233cbcf23fc80f3
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 8451145487
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33cfc3203cfcf3f0f400130f4f3c000033cfcf0032
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 8451145587
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c8f3d00c8001000033c30f4332
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 11014345207
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3233f7cfd30f4f01fc07c3df00400130040c00003000c300301
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccf0fcccf3f3ccff3fc3830e3c3b0f2f0c80f2f0380f3
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 11030345207
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3bcf2ffc80f30cc8032f0c8c3d00000013cf7f32
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 11046345207
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8f3d00cbc320004c3d0000cc03f0033d
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03ccccf0f3fff233cbcf23fc833e
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 12294345207
noncomputable def c242tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x96db6e8ed025aeb3a3b40969f6e8ed025a001e3b4004d9d6c590013b75b16409680ee8ed001203bb165b1680008ad4b62000a924000000220100000000401b190000100001a00022b40049dd6c59
noncomputable def c242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b627def6e92d8db7bdba4b6203ef6e92d8d9d6dba4b63b75b6e92d8badbdba0270001f6e92d8800091e4b62001f6e8002000058a03620000e0a2d880003826c6800016292d89dd6dba
noncomputable def c242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40516380909) c242tll c242tlr
noncomputable def c242trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12eb3acdc0049f6eb37000003bacdc00059d6b270001b75ac9d2d880eeb370000eb5920c09c6f6edda0000775920c09c1f6edda027003bb76809c3acedda02716dbb768000000b693
noncomputable def c242trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x13676db8c004eddb6e3001203edb8c096ef7b7474b62002db4c0049ddb6e3025a7dedd1c09680fb747025aeb6dd1db1680077470013bdbacdc0068007747025a7759d1c096db7b747
noncomputable def c242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1303833399) c242trl c242trr
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1295183756730) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1bdeedbd9f7b75b603ef6eb59d63badbdbadb71f6e759c03b80038000), (unpackWindows 6 3 5 0x12d8b62d025a00340048000), c242t⟩
theorem c242tll_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tll.values = true := by
  decide +kernel
theorem c242tlr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tlr.values = true := by
  decide +kernel
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40516380909) c242tll c242tlr (by decide +kernel) c242tll_closed c242tlr_closed
theorem c242trl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242trl.values = true := by
  decide +kernel
theorem c242trr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242trr.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1303833399) c242trl c242trr (by decide +kernel) c242trl_closed c242trr_closed
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1295183756730) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 12326345207
noncomputable def c243tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x25ab73a3b4004b9d6c590013b75b16409680078ed001a00022b52d88002acd00000000401b1980001000000000880400480eec59
noncomputable def c243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b63bdef6e92d8816edba4b62b76f6e92d8bb7bdba6c6a00016292d8800099e025bbdba3b40d880003820008000162809c0007dba
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40461854957) c243tll c243tlr
noncomputable def c243trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12edbacdc0006dd6b27000003bacdc004adceb370000eb5920c000000b6930270edbb76809c6f6edda0000775920c00039d6b27
noncomputable def c243trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4eddb6e34b62002dd5c00480fb6e30012e76db8c096bb7b747001a001dd1c096816e747025ab76dd1c096ef7b747
noncomputable def c243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324804919) c243trl c243trr
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41923964378) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6f7b76f6b76f6eb39d6dedcedb96e7016e01dc002c0038000), (unpackWindows 5 3 5 0x25b1025a00340048000), c243t⟩
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tll.values = true := by
  decide +kernel
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlr.values = true := by
  decide +kernel
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40461854957) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243trl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trl.values = true := by
  decide +kernel
theorem c243trr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trr.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324804919) c243trl c243trr (by decide +kernel) c243trl_closed c243trr_closed
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41923964378) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 21251145227
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc032f0c80f30f30001000000c0330c3d
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 21251145327
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccfff3c8332fccbff200c8c3d3cf43cc00003000007c32
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 21251145367
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80f3f0c8f3d00c800100003cc30f4332
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 21251145427
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0f333fc03230f7c3df0cbffc0ff0ffc33f0000f003c3cf3f0001
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 21251145487
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3203ccc3d00003fc0004032
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 23830345207
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccffffcbf32f3c83cef0c8f3d00c8001000030030f4332
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 14851169287
noncomputable def c250tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc330030c0cc3000cc00030300c0000003000cc000c0c0
noncomputable def c250tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ccccc3000ccc0333300c0f3033cc00c030330c
noncomputable def c250tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c250tlll c250tllr
noncomputable def c250tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00733cc000070001c0f30c3cccc330cccc00f3033cc
noncomputable def c250tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303dc00f4c03d0c0f73301c0c04c3010cc04003d
noncomputable def c250tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c250tlrl c250tlrr
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c250tll c250tlr
noncomputable def c250trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f4f0fd0f3f73cfdcccf430fd00cf7033d30cf730fd
noncomputable def c250trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c33c8ccf2300ccc0f2300c800f2c03c80cf2
noncomputable def c250trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c250trll c250trlr
noncomputable def c250trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3c0fccc3f30cfccccf3303cc30f3cc3cc03f3
noncomputable def c250trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccff303fc0cffc33fc00ffc00fcc03fc0cff00ff
noncomputable def c250trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c250trrl c250trrr
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c250t⟩
theorem c250tlll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlll.values = true := by
  decide +kernel
theorem c250tllr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tllr.values = true := by
  decide +kernel
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c250tlll c250tllr (by decide +kernel) c250tlll_closed c250tllr_closed
theorem c250tlrl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlrl.values = true := by
  decide +kernel
theorem c250tlrr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlrr.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c250tlrl c250tlrr (by decide +kernel) c250tlrl_closed c250tlrr_closed
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trll.values = true := by
  decide +kernel
theorem c250trlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trlr.values = true := by
  decide +kernel
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c250trll c250trlr (by decide +kernel) c250trll_closed c250trlr_closed
theorem c250trrl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trrl.values = true := by
  decide +kernel
theorem c250trrr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trrr.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c250trrl c250trrr (by decide +kernel) c250trrl_closed c250trrr_closed
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 774369387
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cff3303cf333c0383333cccc3d3307cc1000400003330ccc004032
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 777569387
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cff3303cf333c0383333cccc3d3307cc1000400003330ccc004032
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 780769387
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cff3303cf333c0383333cccc3d3307cc1000400003330ccc004032
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 790369387
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d3cf4fc10c04cc100f40cc0f30f000000c000300001
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3c33b3ce0ccc3f2c0383323ff403203cb30e
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 822369387
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4fc10c04cc130f40cc0f30cc000000c03f00001
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3c3fb3fe0ccc3f2c0f83323ff403203cb33e
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 825569387
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300cb03e0ccccc100000cc0004c3d
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 806369467
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c0003f0c3d
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 14851169487
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03203cc0010003c0003f0c3d
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 2063977207
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c80ce03ccc3d00000010f040fd
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 14895977207
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203f80f30f04c3d0003c0000040fd
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 774385427
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3ce03cc0f233f4032033803d03f000100f00003003c0030f0c3d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 14879985207
noncomputable def c262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc130f7cc1fc04cc13f07fc00007cc00000cc03f03c01
noncomputable def c262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc80f200cb0320ccbcfd3ff7f3d0cf4f3d33f7ffd
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c262tll c262tlr
noncomputable def c262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff38c330f3b3ce3f3b0ce333b30ecfcb00e033bcce
noncomputable def c262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3fcfff30cfccf3f3cff330cccf3303cc3f3
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tll.values = true := by
  decide +kernel
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tlr.values = true := by
  decide +kernel
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trl.values = true := by
  decide +kernel
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trr.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 806385427
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f80010003c0030f0c3d
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 14895985207
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe03ccc3d0003c000004032
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 12294393207
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f0f3033ff33ccccf3303cf00e30f403233040000007001f304333
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 12326393207
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc8c0f23cff4f03d3c3f4fffd300f43f010c30400010000330000cc04303d
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0033c030f03c3c30cf0cfcc00f30c3cc0c3333fc8c03e00ccc3ff3
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 2127841327
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323007c0100c800100030000033001
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf33cfcf3033c0f3303bc0ec0cf0f3
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 2127841527
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3203cbf01cc04f0100c8001c0070c000000c000f0301
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fff3cfccff3c03c0f3c3cfcce3038ccec0cc3f3
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 3407889207
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f00400d00cb00100030000004c01
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf33cfcf3033c0f3303bc0ec0cf0f3
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 3407969207
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3203c803d3c07f0100cb0010c070c000000c00007301
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fff3cfccff3c03c0f3c3cfcce3038ccec0cc3f3
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 8527849207
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc004f00fc00001f00030000030003003300
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccb03230c83323037c0df00400dc034032
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccccce3f3b033f038f0e33c8ff2303bf0e
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfcf00fc3cccf3f3cf30f
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 8527857207
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01f007f0000070010c033000000c00f000f00
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccb03230c83323037c0dcc0400dc034032
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033cccff0e3338fce303bc0e33c83f23fc8f0e
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf0fcf3f3c3cccf3f3cf00f
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 8527865207
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3007f0000070010c033000000c00f000f00
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb332f034032003700d3037032
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcec0cf3333c3bf0e3fc8c0ef038cce
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00f33cfcf3cfcf30f
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 8527873207
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01f007f0000070010c033000000c00f000f00
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8332ccc8f3200cb032c034c0df034c32
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc033c0cc333fc38cce303bc0e3c38fce
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfcf00fc3cccf3f3cf30f
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 8527889207
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f2cf3cb3332030cb3c32cfcc80c0d000c83f00000003300000073032
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf003ccc0cf3333ccc3330ccc3c0ecffc8300e300cccf33
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 8527897207
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3007f0000070010c033000000c00f000f00
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb332f034032003700d3037032
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcec0cf3333c3bf0e3fc8c0ef038cce
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00f33cfcf3cfcf30f
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 8527905207
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f2cf3cb3332030cb3c32cfcc80c0d000c83f00000003300000073032
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf003ccc0cf3333ccc3330ccc3c0ecffc8300e300cccf33
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 8527929207
noncomputable def c278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3007f0000070010c033000000c00f000f00
noncomputable def c278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb332f0f403200f703d30f7032
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c278tll c278tlr
noncomputable def c278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcec0cf3333c3bf0e3fc8c0ef038cce
noncomputable def c278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00f33cfcf3cfcf30f
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c278t⟩
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tll.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tlr.values = true := by
  decide +kernel
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trl.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trr.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part018
