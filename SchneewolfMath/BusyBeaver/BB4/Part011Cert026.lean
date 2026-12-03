import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c806M : Machine 4 := unpackMachine4 744313367
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c01f00403df0300010000c003033001
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccc3ec0c803ec0fbc3e
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 10945913427
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33203ccf3d00f4c3d0cf4032
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 705913447
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3c0cb03d00c80f3f004001c004c3c0000c00f0f003d
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 8385913467
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dfcf00010cf0c3cf0f0f3c3300f00fc03c000000c000c03cc0
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf03cccf2f3c80cf0cc8032f0c8f3df0f433dfcf7f32
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 9665913467
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0403dfcf3c3c3cf0001f303f003303c000000c003c00c3c
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf03cc0f2f3c80cf0cc8032f0c8f3df0f433dfcf7f32
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 12225913467
noncomputable def c811tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cc0f300f000000c00f003f00
noncomputable def c811tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf403d3cf3f3c0004c3d
noncomputable def c811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c811tll c811tlr
noncomputable def c811trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0330ccff3200cbc320ccbcf2
noncomputable def c811trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c811trl c811trr
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tll_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tll.values = true := by
  decide +kernel
theorem c811tlr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tlr.values = true := by
  decide +kernel
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c811tll c811tlr (by decide +kernel) c811tll_closed c811tlr_closed
theorem c811trl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811trl.values = true := by
  decide +kernel
theorem c811trr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811trr.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c811trl c811trr (by decide +kernel) c811trl_closed c811trr_closed
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 8449913207
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00c833d3cf433200f4cc000043000000c003c00c3d
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 9729913247
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33301000f4c30100c0703010cc040001c0004300c000003000cc030c001
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300cf3033cc0f3003cf00f30033c00f2c03c800320c0f7303dc00c8c0f2
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 9729913267
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dc0f4c3d3c04301cc0403d0004c0c3c30f000000c003303001
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf033f0cfc3cf0f203cccf3cccb0320ccbf3dccf4f3d00c80f2
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 9729913287
noncomputable def c815tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3010cc07330c0000730010c033300c000003000cc000330c
noncomputable def c815tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf4c33d0ccf7333dcc0f4f03d000f4c03d0c0f4033d
noncomputable def c815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c815tll c815tlr
noncomputable def c815trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f3033cc00f3303cc30f3033c8ccf2300c800f2303c8c033
noncomputable def c815trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33c0ccf3333c3ccf3033c30cf0f3cf3cf30033f30cf
noncomputable def c815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c815trl c815trr
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c815t⟩
theorem c815tll_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tll.values = true := by
  decide +kernel
theorem c815tlr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tlr.values = true := by
  decide +kernel
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c815tll c815tlr (by decide +kernel) c815tll_closed c815tlr_closed
theorem c815trl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815trl.values = true := by
  decide +kernel
theorem c815trr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815trr.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c815trl c815trr (by decide +kernel) c815trl_closed c815trr_closed
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 9729913467
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0403dfcf3c3c3cf0001f303f003303c000000c003c00c3c
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf03cc0f2f3c80cf0cc8032f0c8f3df0f433dfcf7f32
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 9729913487
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccf4333d3ccf7f03df00f4303d00cf4030100007f0010c0f000000c00330000ccf0003d
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff33c3ccf3f33ff0cf0033cf0cf0333c0cf33c3cff0f33c0cfc032003c80cf2003ccfcf3
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 12293113207
noncomputable def c818tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc304c001f000400010000300000c0030001
noncomputable def c818tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cb303d000cb003d3c307f0c1000f4303d
noncomputable def c818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c818tll c818tlr
noncomputable def c818trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cccc3333cccccc333f00380333c0ccfc333
noncomputable def c818trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033f00cf3033fc0f3003cf00f3303cc00cf
noncomputable def c818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c818trl c818trr
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c818t⟩
theorem c818tll_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tll.values = true := by
  decide +kernel
theorem c818tlr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tlr.values = true := by
  decide +kernel
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c818tll c818tlr (by decide +kernel) c818tll_closed c818tlr_closed
theorem c818trl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818trl.values = true := by
  decide +kernel
theorem c818trr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818trr.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c818trl c818trr (by decide +kernel) c818trl_closed c818trr_closed
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 12296313207
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00e000c8c00e0c0f4003dc00f7303d3c30430c1cc3040001000003000c0007f0c1
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cfc033cc0cff03cf00f3303cc00cffcccf33333cccfc333c0cccc3330cccc00f3
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 12299513207
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003b00323003b303dc00f4303d000cbf0c1cc304f0c1c000400000c00000010c304003d
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cfc033cc0cff03cf00f3303cc00cffcccf33333cccfc333c0cccc3330cccc00f3
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 12309113207
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c032c038333330403d0000c000004c3d
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 12315513207
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033f00e00c8c320ccccc100f7c000000c000004c3d
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 12331513207
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303d000cbf0c1000f4303d0000430c10000030003c000f0c1
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033ff333003cc00cf0cccf3333300fbc03e00cccf333
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 12341113207
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cc100f4cc00000c003c00001
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303cf03e3cf40320ccb33e
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 12344313207
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c032c0f8333330403d0000c000004c3d
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 21249913247
noncomputable def c826tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x433cc03f303fcc03f0030cc00000300000f0003cc
noncomputable def c826tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff430fd3c3f403fd3c0f400fd000f4c03d0c0f4c0fd
noncomputable def c826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c826tll c826tlr
noncomputable def c826trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc03f203fc800f30fff4fffd3cff40ffd33ff40032
noncomputable def c826trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00ffc33ff03ffc00ff0cfcc0ff30ffcc30ff
noncomputable def c826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c826trl c826trr
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c826t⟩
theorem c826tll_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tll.values = true := by
  decide +kernel
theorem c826tlr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tlr.values = true := by
  decide +kernel
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c826tll c826tlr (by decide +kernel) c826tll_closed c826tlr_closed
theorem c826trl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826trl.values = true := by
  decide +kernel
theorem c826trr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826trr.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c826trl c826trr (by decide +kernel) c826trl_closed c826trr_closed
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 21249913287
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf43ccc000040f010f30003c00000030000c30030cc
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcc03f30cfc00ff00fc800f300cf4333d000c80cf3
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 21249913447
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd0c0f4f03d03c043ffc00004003d0cff030fc00ff003c000000300003f000ffc
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff00ffc00ff0c3fc33ff03fc8003200fc83ffd0cff4f3fd3fff400f3
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 21249913487
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03f003fc03f20c0f40032003cc000103c0403c00000030000c3f0003d
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 22536313207
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03203380f30f0403d0000c000004c3d
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 22539513207
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc03200380ce0f0403d0000c000004c3d
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 22542713207
noncomputable def c832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c004c010000c0000040c1
noncomputable def c832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdc0f4c3df0f7cfd
noncomputable def c832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c832tll c832tlr
noncomputable def c832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc03303cf0f3c3383cec0c800e033b3ce
noncomputable def c832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ffcfccff300ff0ff
noncomputable def c832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c832trl c832trr
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c832t⟩
theorem c832tll_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tll.values = true := by
  decide +kernel
theorem c832tlr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tlr.values = true := by
  decide +kernel
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c832tll c832tlr (by decide +kernel) c832tll_closed c832tlr_closed
theorem c832trl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832trl.values = true := by
  decide +kernel
theorem c832trr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832trr.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c832trl c832trr (by decide +kernel) c832trl_closed c832trr_closed
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 22549113207
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc0ce03cc0320cf4f3d0cc803d00043c13c0000030003003300c3d
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 22558713207
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0403d0f073c13f07c0133040010000c00c007cc1
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0380cefff4032c0c83fdcff4cfd30f7c3df3f4ffd
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c834tll c834tlr
noncomputable def c834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fccc0f3c3cc333ccccc330f3b3cef0ccf33
noncomputable def c834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcfccff3ffcccff
noncomputable def c834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c834trl c834trr
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834trl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trl.values = true := by
  decide +kernel
theorem c834trr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trr.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c834trl c834trr (by decide +kernel) c834trl_closed c834trr_closed
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 22568313207
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03203f80f30f0403d0000c000004c3d
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 22571513207
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e00cbc323ff4cfd0ff7ffd30f43c100f7c000000c000007c3d
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff03ccffefffbcfe03f8cfe0ff83f3
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 22574713207
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd0f0403d0000c000004c3d
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3f303f83fe03ccc3f
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 23809913227
noncomputable def c838tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33030cccc330c00c0000300000c003c00c
noncomputable def c838tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7003d0c0f7c00100007000130004003d
noncomputable def c838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c838tll c838tlr
noncomputable def c838trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc833f2ccfc8c3f2c00c803f2c0fcbc3f2
noncomputable def c838trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff00ff303ffc0f3003cf00f3303cc00ff
noncomputable def c838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c838trl c838trr
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c838t⟩
theorem c838tll_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tll.values = true := by
  decide +kernel
theorem c838tlr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tlr.values = true := by
  decide +kernel
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c838tll c838tlr (by decide +kernel) c838tll_closed c838tlr_closed
theorem c838trl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trl.values = true := by
  decide +kernel
theorem c838trr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trr.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c838trl c838trr (by decide +kernel) c838trl_closed c838trr_closed
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 2) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 837113207
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4c01f00400100030003003001
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfc0e00cb03230380f3
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 840313207
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3303bc0ec3cc03dc0f40010000c00c004032
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 843513207
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccc0ef03b0f300c803dc0f40010000c00c007032
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 11086713207
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0cb333d000c8033d0c0f7303d0ccf400010f300fcc00c30000000c000f0003c300003d
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf333ccc0f3033cc00cf300cc330eccc38300e0cccb3332cc03800f3
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
