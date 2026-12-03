import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c317M : Machine 4 := unpackMachine4 798689367
noncomputable def c317tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c00cc033300003003c00000003000cc0033c00
noncomputable def c317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc004330c00004300c033003cc0cf3003c0c
noncomputable def c317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209088) c317tll c317tlr
noncomputable def c317trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8033d30cf40c3d00c04003d300f4cc3d
noncomputable def c317trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc000e0303800f2030c8cc3230cc80cf2
noncomputable def c317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c317trl c317trr
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c317t⟩
theorem c317tll_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tll.values = true := by
  decide +kernel
theorem c317tlr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tlr.values = true := by
  decide +kernel
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209088) c317tll c317tlr (by decide +kernel) c317tll_closed c317tlr_closed
theorem c317trl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317trl.values = true := by
  decide +kernel
theorem c317trr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317trr.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c317trl c317trr (by decide +kernel) c317trl_closed c317trr_closed
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 862689367
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330001f300c0c3c33f000303c000000c003c00cc0
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc3323cc80f23cf403200f4c3d0cf4c32
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 926689367
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc00e00c80f200cc0010c040c00000c00303003d
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 174689367
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c070c10c04001c00730130330c03300f000000c000300f0c
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03330c33e00fb03e300c33203cb33dc0f433d00cb0f2
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 238689367
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c070013c300010c070c03300f000000c000300c0c
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc033c0c03e03cb0f2c0fb0320ccb33dc0f433d00cb332
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 302689367
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc073301c0c07000100c04c301cc030c0c00c03000c0000003000c03000001
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003cc00f0003300f800033000cc0f2000f800f2c00f40032c03cb003e
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 814689367
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc333cc03030f0c03030c00000c003c00cc0
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f4f01fc07cc1f004301f330001c007301
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c323tll c323tlr
noncomputable def c323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3203c8332ccc8f32fcf40320cf733d3cf7032
noncomputable def c323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc333ccccf3ccf8f3e00fb03e0cfbf3e
noncomputable def c323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c323trl c323trr
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323trl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323trl.values = true := by
  decide +kernel
theorem c323trr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323trr.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c323trl c323trr (by decide +kernel) c323trl_closed c323trr_closed
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 878689367
noncomputable def c324tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030cc0f300c0c3c03f000000c00f0000c0
noncomputable def c324tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0c0403d30f7cccfc300cc3330001
noncomputable def c324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c324tll c324tlr
noncomputable def c324trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f2f3c803ef0c83323cf7f3d00cbf32
noncomputable def c324trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333ccc330cf8f3efcfbc33
noncomputable def c324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c324trl c324trr
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c324t⟩
theorem c324tll_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tll.values = true := by
  decide +kernel
theorem c324tlr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tlr.values = true := by
  decide +kernel
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c324tll c324tlr (by decide +kernel) c324tll_closed c324tlr_closed
theorem c324trl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324trl.values = true := by
  decide +kernel
theorem c324trr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324trr.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c324trl c324trr (by decide +kernel) c324trl_closed c324trr_closed
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 942689367
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3300c80f200f80010c040c00000c00303003d
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 2561889387
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03d00c80f230300010000c000300301
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 5249889387
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03d00c80f230300010000c000300301
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 5313889387
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03d00c80f230300010000c000300301
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 5953889387
noncomputable def c329tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330f00cfc03000c00000030003c000300c
noncomputable def c329tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cb303d000c8003df0330000100c04303d
noncomputable def c329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c329tll c329tlr
noncomputable def c329trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc033f00cff0f2003c830f23c3c80033
noncomputable def c329trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03f300f3c03c000fcccccf333fcccc300f
noncomputable def c329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c329trl c329trr
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c329t⟩
theorem c329tll_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tll.values = true := by
  decide +kernel
theorem c329tlr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tlr.values = true := by
  decide +kernel
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c329tll c329tlr (by decide +kernel) c329tll_closed c329tlr_closed
theorem c329trl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329trl.values = true := by
  decide +kernel
theorem c329trr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329trr.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c329trl c329trr (by decide +kernel) c329trl_closed c329trr_closed
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 11649889387
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03d00c80f230300010000c000300301
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 12289889387
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c00cc033300003003c00000003000cc0033c00
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc004330c00004300c033003cc0cf3003c0c
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209088) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8033d30cf40c3d00c04003d300f4cc3d
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c00330003c00f2030c8cc3230cc80cf2
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209088) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 15361889387
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x301cc070013c3000130070c03300f000000c000300c0c
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fccc80f2c3c8032c0c833d00f703dccf4332
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 16897889387
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc303030cc3230f403203c8301033000103000003003c00303003d
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 17153889387
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330001f300c0c3c33f000303c000000c003c00cc0
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30300fc3323cc80f23cf403200f4c3d0cf4c32
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 17537889387
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d0c07ccc000403d0330c0cf033c000000c000300ccc
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cffcf20ccc0f230cbc3233c8cf3
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 17793889387
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330001f300c0c3c33f000303c000000c003c00cc0
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33300fc3323cc80f23cf403200f4c3d0cf4c32
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 17857889387
noncomputable def c337tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cf300fc0ff03f000303c000000c003c00cc0
noncomputable def c337tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f40010c0403df330fccfc300cc3333fcc
noncomputable def c337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c337tll c337tlr
noncomputable def c337trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8f32fcc80f230cbc323cf7f3d00c8332
noncomputable def c337trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f03cc3f33fcbff20ccc03f
noncomputable def c337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c337trl c337trr
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c337t⟩
theorem c337tll_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tll.values = true := by
  decide +kernel
theorem c337tlr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tlr.values = true := by
  decide +kernel
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c337tll c337tlr (by decide +kernel) c337tll_closed c337tlr_closed
theorem c337trl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337trl.values = true := by
  decide +kernel
theorem c337trr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337trr.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c337trl c337trr (by decide +kernel) c337trl_closed c337trr_closed
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 18049889387
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030130c04c00100007000100c04c0c00c03000c0000003000c0303300c
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003f300ff3003303c83003000ff0032003cb003dccc04003d000cb00f2
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 18113889387
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c070013c300010c070c03300f000000c000300c0c
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcc0303cb0f23c0f0320ccb33dc0f433d00cb332
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 21765089387
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3803f00f403203c80010c040c00000c0030300c1
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 21800289387
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc304f010304301c004c01cc04f0c3300c0c03000003000f00c300001
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff33e00ff03ec3c803e0cfb332c0c8332ccf403dc0f433d00c80f2
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 1889447
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c80032f00cbc03d00c04003d0ccf400010c0f00cfc0030000000c00330003c300f001
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 78689467
noncomputable def c343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3cc300cc0f300f00fc03c000000c000c000c0
noncomputable def c343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f0100070010c070fc33f3f3c0cf0f3c03f3cfc
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c343tll c343tlr
noncomputable def c343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332fcf403230c833dccf4c3d00f703df0f4f3d
noncomputable def c343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c33c3bf0ec00fcf2303b0f2fcc80f233cbc0e
noncomputable def c343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c343trl c343trr
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tll.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tlr.values = true := by
  decide +kernel
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343trl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trl.values = true := by
  decide +kernel
theorem c343trr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trr.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c343trl c343trr (by decide +kernel) c343trl_closed c343trr_closed
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 142689467
noncomputable def c344tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0f3c3303cc030f3f000303c000000c003c030c0
noncomputable def c344tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30403dcc04f01fc04001c004cfc03f30fcf3f0301
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c344tll c344tlr
noncomputable def c344trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f0c8332fcc8f3dfcf433d30f7c3dccf4032
noncomputable def c344trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3c00c303cc0cf0efc3bc0e0038c0e0c38003
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tll.values = true := by
  decide +kernel
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tlr.values = true := by
  decide +kernel
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344trl.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344trr.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 206689467
noncomputable def c345tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0f3c3303cc030f3f000303c000000c003c030c0
noncomputable def c345tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dcc04f01fc04001c004cfc03f30fcf3f0301
noncomputable def c345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c345tll c345tlr
noncomputable def c345trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cbcf20ccbf3203cbf3d00cb33df0f433d3cf7c32
noncomputable def c345trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30f0030c0f3033c3bf0e303bc0e0c38003
noncomputable def c345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c345trl c345trr
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tll_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tll.values = true := by
  decide +kernel
theorem c345tlr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tlr.values = true := by
  decide +kernel
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c345tll c345tlr (by decide +kernel) c345tll_closed c345tlr_closed
theorem c345trl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trl.values = true := by
  decide +kernel
theorem c345trr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trr.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c345trl c345trr (by decide +kernel) c345trl_closed c345trr_closed
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 270689467
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0703010000430fccc3f300010c0f300c0f0303f00000000300000303303c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30003f000cf00ec03cbc0f20000c00323c0cb003d3cc04003d3c0f400f2
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246529) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246529) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 398689467
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303c8c0ef03803200f4c3df0f7c32
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 462689467
noncomputable def c348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0f3c3303cc030f3f000303c000000c003c030c0
noncomputable def c348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33013c04c01f004301f3f000103f30fc33f3001
noncomputable def c348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c348tll c348tlr
noncomputable def c348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332fcf4032c0c833dccf4c3d00f703df0f4f3d
noncomputable def c348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cf0efc3b003f3c8c0efcc80f2c3cbc0e
noncomputable def c348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c348trl c348trr
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tll_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tll.values = true := by
  decide +kernel
theorem c348tlr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tlr.values = true := by
  decide +kernel
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c348tll c348tlr (by decide +kernel) c348tll_closed c348tlr_closed
theorem c348trl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348trl.values = true := by
  decide +kernel
theorem c348trr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348trr.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c348trl c348trr (by decide +kernel) c348trl_closed c348trr_closed
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 526689467
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04cfcf3f00010300c3c0000c00f0000fc
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303c8c0ef038c3230f7c3d00cbc32
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 718689467
noncomputable def c350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f30c03303cc03c03f000000c00f0000c0
noncomputable def c350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070010c0730133f3cfcfcf00fcc3f0001
noncomputable def c350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c350tll c350tlr
noncomputable def c350trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c350trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cf333303bc0e03cb0f2f3c8f0e
noncomputable def c350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c350trl c350trr
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tll_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tll.values = true := by
  decide +kernel
theorem c350tlr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tlr.values = true := by
  decide +kernel
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c350tll c350tlr (by decide +kernel) c350tll_closed c350tlr_closed
theorem c350trl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350trl.values = true := by
  decide +kernel
theorem c350trr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350trr.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c350trl c350trr (by decide +kernel) c350trl_closed c350trr_closed
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 782689467
noncomputable def c351tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf0c3c3303cc0f0f3f000303c000000c003c030c0
noncomputable def c351tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f7f01cc04f0133070013007cfcc3f0cfc0004301
noncomputable def c351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c351tll c351tlr
noncomputable def c351trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb332f0c8332fccbf3d00cb33df0f433d3cf7032
noncomputable def c351trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3c0cc333ccccf0efc3bc0ec038c0ecc38033
noncomputable def c351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c351trl c351trr
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c351t⟩
theorem c351tll_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tll.values = true := by
  decide +kernel
theorem c351tlr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tlr.values = true := by
  decide +kernel
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c351tll c351tlr (by decide +kernel) c351tll_closed c351tlr_closed
theorem c351trl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351trl.values = true := by
  decide +kernel
theorem c351trr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351trr.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c351trl c351trr (by decide +kernel) c351trl_closed c351trr_closed
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 846689467
noncomputable def c352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0f3c3303cc030f3f000303c000000c003c030c0
noncomputable def c352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0100f4301cc04f01f3f000103f30fc33f3001
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c352tll c352tlr
noncomputable def c352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc803230cbc32ccf4f3d30f7c3d0cf7f3d
noncomputable def c352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccf0efc3b033f3c8c0e03cb0f233cbc0e
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c352t⟩
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tll.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tlr.values = true := by
  decide +kernel
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352trl.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352trr.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
