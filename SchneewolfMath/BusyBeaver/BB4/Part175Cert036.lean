import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c2804M : Machine 4 := unpackMachine4 8996613297
noncomputable def c2804tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf30f0cc00f30fff003fc03ff0fffc0f3f0fc3c033f00c3c000303c0c3f0303c3c3f3f0
noncomputable def c2804tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff4f0fd00ff40ff13fcc400f10c3f40f310ccc4f3313c0c40fcc0ff30ffcc00cc43f31
noncomputable def c2804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2804tll c2804tlr
noncomputable def c2804trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf8303e3c0f8ffc2fcf083fc2fff0833c23c30bf0c2fc0080ffd0fff4fffd0c308f3c2
noncomputable def c2804trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f3c0fcf33f3cc3cff033c03cff0f3c00cf0fffbc00f3fcf8f33e03cf83f3e0cff8c0cf
noncomputable def c2804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c2804trl c2804trr
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2804t⟩
theorem c2804tll_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804tll.values = true := by
  decide +kernel
theorem c2804tlr_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804tlr.values = true := by
  decide +kernel
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2804tll c2804tlr (by decide +kernel) c2804tll_closed c2804tlr_closed
theorem c2804trl_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804trl.values = true := by
  decide +kernel
theorem c2804trr_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804trr.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c2804trl c2804trr (by decide +kernel) c2804trl_closed c2804trr_closed
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 8996773297
noncomputable def c2805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40310cc40f1f3c3ff000c3c30fcc03cc
noncomputable def c2805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf3f08c3e3008f023308f3e
noncomputable def c2805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2805tl c2805tr
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2805t⟩
theorem c2805tl_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tl.values = true := by
  decide +kernel
theorem c2805tr_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tr.values = true := by
  decide +kernel
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2805tl c2805tr (by decide +kernel) c2805tl_closed c2805tr_closed
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 8997253297
noncomputable def c2806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3313cc7fcc30c7c31f3303cc00c3c303330fcc
noncomputable def c2806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33fcf230fb00ff3f7c3203c7c3d33f4cf2
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2806t⟩
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tl.values = true := by
  decide +kernel
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tr.values = true := by
  decide +kernel
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 8997413297
noncomputable def c2807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc43313cc4fcc00c3c300f33fcc
noncomputable def c2807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc3e033fcf233f7cfd33c8c3e
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2807t⟩
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tl.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tr.values = true := by
  decide +kernel
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 8997893297
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33f4cf230f833100c3c300f300f1
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 8998053297
noncomputable def c2809tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c4033103f303fcc3ff3003cc0cf300ff0000c0f0303c330f3cc
noncomputable def c2809tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff40ffd3c3f403fd0cff400f103fc43f313ccc40f313fcc430fd
noncomputable def c2809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c2809tll c2809tlr
noncomputable def c2809trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc8303efcfc83ff23ffcbf0f20cfc830f23fff7f0323c3c8f3f2
noncomputable def c2809trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcff3f3cc3cff0f3c0fcf3033fc0cf0fffbc00f0033c03cf
noncomputable def c2809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2809trl c2809trr
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2809t⟩
theorem c2809tll_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tll.values = true := by
  decide +kernel
theorem c2809tlr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tlr.values = true := by
  decide +kernel
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c2809tll c2809tlr (by decide +kernel) c2809tll_closed c2809tlr_closed
theorem c2809trl_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809trl.values = true := by
  decide +kernel
theorem c2809trr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809trr.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2809trl c2809trr (by decide +kernel) c2809trl_closed c2809trr_closed
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 8998373297
noncomputable def c2810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccf23fc8c3e0cc40f100c3c300f30cfd
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2810t⟩
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  decide +kernel
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 10275653297
noncomputable def c2811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c30230f80f100c3c300f30cfd
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2811t⟩
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  decide +kernel
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 10275813297
noncomputable def c2812tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f30f0ccfc33003cc00fc303f0000c030303c0c3c3f0
noncomputable def c2812tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fd3ffc7fff1003f70ff1003c700f103fc7cff1
noncomputable def c2812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c2812tll c2812tlr
noncomputable def c2812trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c302fc0080302c0c0bc002cc3f40002c0008f002
noncomputable def c2812trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cffcffbc00f0033c33fec0308003e0c0fb33fe
noncomputable def c2812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c2812trl c2812trr
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2812t⟩
theorem c2812tll_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812tll.values = true := by
  decide +kernel
theorem c2812tlr_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812tlr.values = true := by
  decide +kernel
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c2812tll c2812tlr (by decide +kernel) c2812tll_closed c2812tlr_closed
theorem c2812trl_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812trl.values = true := by
  decide +kernel
theorem c2812trr_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812trr.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c2812trl c2812trr (by decide +kernel) c2812trl_closed c2812trr_closed
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 10276293297
noncomputable def c2813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf30f8ffd0c08f3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2813t⟩
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  decide +kernel
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 10276613297
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf80cf0c08ffd0008c3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 10277093297
noncomputable def c2815tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff03cfc3f3f003fc0f0f0fc3c3f030000c0f0300c3c033f0
noncomputable def c2815tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f403fd003c40ff10c3f40fcc0ff3033cc3c33003cc3cf30ffcc
noncomputable def c2815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2815tll c2815tlr
noncomputable def c2815trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc8303e3ccc80f320fcc8f03200cc83ffd3cff40ffd3fff43332
noncomputable def c2815trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcff3f3cc3cff0f3c0fcf3033fc0cf0fffbc00f0033c03cf
noncomputable def c2815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2815trl c2815trr
noncomputable def c2815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2815tl c2815tr
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2815t⟩
theorem c2815tll_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tll.values = true := by
  decide +kernel
theorem c2815tlr_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tlr.values = true := by
  decide +kernel
theorem c2815tl_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2815tll c2815tlr (by decide +kernel) c2815tll_closed c2815tlr_closed
theorem c2815trl_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815trl.values = true := by
  decide +kernel
theorem c2815trr_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815trr.values = true := by
  decide +kernel
theorem c2815tr_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2815trl c2815trr (by decide +kernel) c2815trl_closed c2815trr_closed
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2815tl c2815tr (by decide +kernel) c2815tl_closed c2815tr_closed
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 10277253297
noncomputable def c2816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4fcc00c3c300f33fcc
noncomputable def c2816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc3e033ff32f3f43323cc8c3e
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2816t⟩
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tl.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tr.values = true := by
  decide +kernel
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 10277413297
noncomputable def c2817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4fcc00c3c300f33fcc
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc3e033fcf23ccbf3233c8c3e
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2817t⟩
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tl.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 10278053297
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf30f8ffd0cc8f3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 10278213297
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf3e033c3f20cc80f230f8cfd0f300f1f3c0030f0c3f30ffc0ffd
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 11683333297
noncomputable def c2820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e0c0c0f100c3c300f30cfd
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2820t⟩
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  decide +kernel
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 12323333297
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4fcc00c3c300f33fcc
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff33033c333f3f4c3ef0f8f33
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 15395493297
noncomputable def c2822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3103c73cc3f33fcc03330cc00c3030f0c03cc
noncomputable def c2822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc3ef0f803f33f7cfd33c7cf130f7c02
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2822t⟩
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tl.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tr.values = true := by
  decide +kernel
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 15395653297
noncomputable def c2823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4fccff33031c3303cc00c3c3003333cc
noncomputable def c2823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3e00fc0fff3f4c02c3c4c3d33f7c02
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2823t⟩
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tl.values = true := by
  decide +kernel
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tr.values = true := by
  decide +kernel
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 15395813297
noncomputable def c2824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4fccff30c31c3303cc00c3c3003333cc
noncomputable def c2824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3e00fc0ff000b00230f4cfdf3f7c02
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2824t⟩
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tl.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tr.values = true := by
  decide +kernel
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 15396453297
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff33f7c0230f8c3103c40cc00c3c300f30c3d
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 15396613297
noncomputable def c2826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff33f7c0230f8c3103c40cc00c3c300f30c3d
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2826t⟩
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  decide +kernel
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 15396773297
noncomputable def c2827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c4fccff30c31c3303cc00c3c3003333cc
noncomputable def c2827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ff0fc0fff008c3e30f4cfdf3f403f
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2827t⟩
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tl.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tr.values = true := by
  decide +kernel
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 15397093297
noncomputable def c2828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cf30fccff330cc00c3c3003303cc
noncomputable def c2828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30f803f03ffcfdc3c4c3d33f7c32
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2828t⟩
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tl.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tr.values = true := by
  decide +kernel
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 15397253297
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4fccff30c31c3303cc00c3c3003333cc
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30f803f03ffcfdc3c4c3d33f7c32
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 15397413297
noncomputable def c2830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cf30fccff330cc00c3c3003303cc
noncomputable def c2830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30f803f03ffcfdc3c4c3d33f7c32
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2830t⟩
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tl.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tr.values = true := by
  decide +kernel
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 15397893297
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c43cccf330cc00c3c300330ccc
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03fc0ffc32c3c4c3d33f4c3e
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 15398053297
noncomputable def c2832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff33f7c3230f8c3103c40cc00c3c300f30c3d
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2832t⟩
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  decide +kernel
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 15398373297
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10f333cc30c70cc00c3c300330ccc
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00ff03f03ffc3230f7c3d33f4c3e
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 16675333297
noncomputable def c2834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff33f4c3e0f30030f0c00f1
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2834t⟩
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  decide +kernel
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 18467333297
noncomputable def c2835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc0330fc0f100c3c300f30cfd
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2835t⟩
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  decide +kernel
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 20515333297
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcc003c4f3cc3c33003cc03f30f3f003fc0f0f0000c0f03000fc0fff0
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffff3ffc03ff003ffc0fff0ffc33fe0fff83ffd0c3f433fd0c0fbc03f
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 23075653297
noncomputable def c2837tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc03fc0fff03c33003f0000c0f0303c3c0f3f0
noncomputable def c2837tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd003f7c0fd0c3f40ff103f30ffcc003c7c03d
noncomputable def c2837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2837tll c2837tlr
noncomputable def c2837trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc200f08f3c203f083ffd0cff40ffdf3ff4f0c2
noncomputable def c2837trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff00fffc3ff03ffc00ff0cff83ffef00ffc0ff
noncomputable def c2837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2837trl c2837trr
noncomputable def c2837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2837tl c2837tr
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2837t⟩
theorem c2837tll_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837tll.values = true := by
  decide +kernel
theorem c2837tlr_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837tlr.values = true := by
  decide +kernel
theorem c2837tl_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2837tll c2837tlr (by decide +kernel) c2837tll_closed c2837tlr_closed
theorem c2837trl_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837trl.values = true := by
  decide +kernel
theorem c2837trr_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837trr.values = true := by
  decide +kernel
theorem c2837tr_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2837trl c2837trr (by decide +kernel) c2837trl_closed c2837trr_closed
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2837tl c2837tr (by decide +kernel) c2837tl_closed c2837tr_closed
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 23075973297
noncomputable def c2838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f80f100c3c300f30cfd
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2838t⟩
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  decide +kernel
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 23076293297
noncomputable def c2839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cf80ff0f08cfd3ff4c3e0f33cf0ffc033000c3c30fcc00f1
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2839t⟩
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  decide +kernel
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 23076613297
noncomputable def c2840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3e03fc3c2000830230f8cfd0f300f1f3c0030f0c3f30ffc0ffd
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2840t⟩
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  decide +kernel
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 23077253297
noncomputable def c2841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f230f80f100c3c300f30cfd
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2841t⟩
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  decide +kernel
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 23077893297
noncomputable def c2842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc8f0f200fc80ff13ff3000f10c3f40fcc0cf30f3cc3c33000303c0c00ff000f303fcc
noncomputable def c2842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ffc0fff33ffcc3fff03fc03fff0ffc00ff0fffbc03f0c0f80ff20ffc8fff20cff8c0ff
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2842t⟩
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842tl.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842tr.values = true := by
  decide +kernel
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 23078053297
noncomputable def c2843tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffd3c3c830fd003c40ff10cff4f3cc03f30f0cc000c0f03000f30ffcc
noncomputable def c2843tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffff3ffc03ff003ffc0fff0ffc33fe0fff8fff23cfc80ff20c0fbc03f
noncomputable def c2843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2843tl c2843tr
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2843t⟩
theorem c2843tl_closed : every (GhostNGram.checkLocal c2843M c2843S 2) c2843tl.values = true := by
  decide +kernel
theorem c2843tr_closed : every (GhostNGram.checkLocal c2843M c2843S 2) c2843tr.values = true := by
  decide +kernel
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 2) c2843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2843tl c2843tr (by decide +kernel) c2843tl_closed c2843tr_closed
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 23078213297
noncomputable def c2844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc8c3e03fc0f100c3c300f30cfd
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2844t⟩
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  decide +kernel
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 24483333297
noncomputable def c2845tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc03fc0fff03c33003f0000c0f0303c3c0f3f0
noncomputable def c2845tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd003f7c0fd0c3f40ff103f30ffcc003c7c03d
noncomputable def c2845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2845tll c2845tlr
noncomputable def c2845trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30cff83ffe3c30c3ffd0cff40ffdf3ff4303e
noncomputable def c2845trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff00fffc3ff03ffc00ff03f0cffc3f00ffc0ff
noncomputable def c2845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c2845trl c2845trr
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2845t⟩
theorem c2845tll_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tll.values = true := by
  decide +kernel
theorem c2845tlr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tlr.values = true := by
  decide +kernel
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2845tll c2845tlr (by decide +kernel) c2845tll_closed c2845tlr_closed
theorem c2845trl_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845trl.values = true := by
  decide +kernel
theorem c2845trr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845trr.values = true := by
  decide +kernel
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c2845trl c2845trr (by decide +kernel) c2845trl_closed c2845trr_closed
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 25123333297
noncomputable def c2846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0fcc0f100c3c300f30cfd
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2846t⟩
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  decide +kernel
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 7715973357
noncomputable def c2847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7fcc0cc7cccfc300cc0f33ff0f3c03f03cc003030c3c30fcc3c0c
noncomputable def c2847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf3ff8f3e33fb00f3f08ffd33080fd30f4f3d33f4c3e
noncomputable def c2847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2847tl c2847tr
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2847t⟩
theorem c2847tl_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tl.values = true := by
  decide +kernel
theorem c2847tr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tr.values = true := by
  decide +kernel
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2847tl c2847tr (by decide +kernel) c2847tl_closed c2847tr_closed
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 14115973357
noncomputable def c2848tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c30c0cf030ff00fc33f0ffc0cf003c30f03cc003030c3c30fcc3cf0
noncomputable def c2848tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f103c70f13cc4331ccc7f313f303cccf30ccc03330ccf333fcc
noncomputable def c2848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2848tll c2848tlr
noncomputable def c2848trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdfcf40fd33f733df0f433dc0f4ff1ffc403d30f4f3d
noncomputable def c2848trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0fffffbcfe3ffb03f3cfbfc230fbcc2fff4cc23f08cfe
noncomputable def c2848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2848trl c2848trr
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2848t⟩
theorem c2848tll_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tll.values = true := by
  decide +kernel
theorem c2848tlr_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tlr.values = true := by
  decide +kernel
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2848tll c2848tlr (by decide +kernel) c2848tll_closed c2848tlr_closed
theorem c2848trl_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848trl.values = true := by
  decide +kernel
theorem c2848trr_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848trr.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2848trl c2848trr (by decide +kernel) c2848trl_closed c2848trr_closed
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 16675973357
noncomputable def c2849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc43f31cfcc4ff3130f33c3cc000c0f03000f300f31
noncomputable def c2849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff0c0fb303e303fcf3c20c3f730fd0cf0bf3c2
noncomputable def c2849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2849tl c2849tr
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2849t⟩
theorem c2849tl_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849tl.values = true := by
  decide +kernel
theorem c2849tr_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849tr.values = true := by
  decide +kernel
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2849tl c2849tr (by decide +kernel) c2849tl_closed c2849tr_closed
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 20515973357
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7fcc0cc7cccfc300cc0f33ff00fc0ff033c0030f0c3f30f3c3c0c
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff3ff8f3e33fb03f3f08ffd3308cfd30f4f3d0ff4c3e
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 21795973357
noncomputable def c2851tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0cfc300cc03c3cf000c3c30fcc3ff0
noncomputable def c2851tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f43f13fc7ff103c4cf13f33fcc0cc7cf1
noncomputable def c2851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2851tll c2851tlr
noncomputable def c2851trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbffd3308fc233f7cfd0cf4f3dfcf4ffd
noncomputable def c2851trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0fff3f8ffe3cfbf3e33fbffe
noncomputable def c2851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2851trl c2851trr
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2851t⟩
theorem c2851tll_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tll.values = true := by
  decide +kernel
theorem c2851tlr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tlr.values = true := by
  decide +kernel
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2851tll c2851tlr (by decide +kernel) c2851tll_closed c2851tlr_closed
theorem c2851trl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851trl.values = true := by
  decide +kernel
theorem c2851trr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851trr.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2851trl c2851trr (by decide +kernel) c2851trl_closed c2851trr_closed
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 23075973357
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f08c3ec0fc0f133f43cc00c3c300cc4cc2
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 2597573357
noncomputable def c2853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03df03f40fcc03cc400f13cfc0fff0000c0f0303c3c003cc
noncomputable def c2853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c303e3c33cf3cf0fff433f2f0ff433fdf3ff43ff2
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2853t⟩
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tl.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tr.values = true := by
  decide +kernel
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 3877573357
noncomputable def c2854tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3c333f03c3c0ff30cc3c33cf03ccc0fc30cccc0f030000c33030cf0c33f30
noncomputable def c2854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fcc03cc733cccf33003cc03f33330ccfc33300ccffc0fff0cf03330cc
noncomputable def c2854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c2854tll c2854tlr
noncomputable def c2854trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc83ff2f3ff7c3fd0cff43ffdf33f7c0fd0c3f7c33df00f7cc3df3cf43cfd
noncomputable def c2854trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cff0ffbcffe3f33fcf3ef03f83c3e0c0fbcc3ef0cfbccfe
noncomputable def c2854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c2854trl c2854trr
noncomputable def c2854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2854tl c2854tr
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c2854t⟩
theorem c2854tll_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tll.values = true := by
  decide +kernel
theorem c2854tlr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tlr.values = true := by
  decide +kernel
theorem c2854tl_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c2854tll c2854tlr (by decide +kernel) c2854tll_closed c2854tlr_closed
theorem c2854trl_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854trl.values = true := by
  decide +kernel
theorem c2854trr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854trr.values = true := by
  decide +kernel
theorem c2854tr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c2854trl c2854trr (by decide +kernel) c2854trl_closed c2854trr_closed
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2854tl c2854tr (by decide +kernel) c2854tl_closed c2854tr_closed
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 7717573357
noncomputable def c2855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7fcc0cc7cccfc300cc0f33c0cffc0c0c03c0030f0c3f30f3c0f0c
noncomputable def c2855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3ff8f3e33fbc0f3fc8ffd33c8f3d00f4c3d33f4c3e
noncomputable def c2855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2855tl c2855tr
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2855t⟩
theorem c2855tl_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tl.values = true := by
  decide +kernel
theorem c2855tr_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tr.values = true := by
  decide +kernel
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2855tl c2855tr (by decide +kernel) c2855tl_closed c2855tr_closed
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 8997573357
noncomputable def c2856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f43cc0cc40f1f3c3ff000c3c30fcc00cc
noncomputable def c2856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf3fc8c3e33f4ffd33c8f3e
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2856t⟩
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tl.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tr.values = true := by
  decide +kernel
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 10277573357
noncomputable def c2857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33cc3e33c8ff23cf8cfd0cc40f1ffc0030f0c3cf00f30ffd
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2857t⟩
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  decide +kernel
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 14117573357
noncomputable def c2858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc3c0cfc300f000c3c30fcc3cf0
noncomputable def c2858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f10fc7fccf3303cc3f30331
noncomputable def c2858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2858tll c2858tlr
noncomputable def c2858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8ffdfff4cfd0cf4f3dfcf7cfd
noncomputable def c2858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcffe30f8f3e33fbc3f
noncomputable def c2858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2858trl c2858trr
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2858t⟩
theorem c2858tll_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tll.values = true := by
  decide +kernel
theorem c2858tlr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tlr.values = true := by
  decide +kernel
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2858tll c2858tlr (by decide +kernel) c2858tll_closed c2858tlr_closed
theorem c2858trl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858trl.values = true := by
  decide +kernel
theorem c2858trr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858trr.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2858trl c2858trr (by decide +kernel) c2858trl_closed c2858trr_closed
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 15397573357
noncomputable def c2859tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1b3d9000006346cf65f4a53461b3d985294d186cf64000934600000716852146cf6400003461b3d995c54d1800001589f4851b3d90000060c00000989f4851b3d9000003000000000000c00014b000003000000257150c00000000385214
noncomputable def c2859tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xf45b9468523c3d16d51a148f0545b9468523c3d16c91a148f0f45b0068523c1516c91a148f0545b5468523c3d16c00e148f0f45b5627d23c1516c00e148f1b3d9852946346cf66571518d1b3d97d2946341516d589f48f0545b0068523c
noncomputable def c2859tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 479219566134836) c2859tlll c2859tllr
noncomputable def c2859tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1b3d195c5626c00544000989b0015195c5626c45b3e14a5711116cf7d295c440001614a57110014b4a5716543d16e536148f0f45b54d8523c1516e536148f0f45b24d8523c3d16c036148f0545b24d8523c1516d536148f000057d295c44
noncomputable def c2859tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1516d295c54f4f45b4a57153d00014000384b4545b0000090d00001295c5454000595c5a12d000003852140400007150c5010000227d21405b3d995c54d886cf6614a535c1b3d900024d88000000003140400005a148501
noncomputable def c2859tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 479221665844592) c2859tlrl c2859tlrr
noncomputable def c2859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 92749832933948) c2859tll c2859tlr
noncomputable def c2859trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x116cf0000e1653d16e53613d24545b4a570f593d16c93613d24f45b94684f493d16c03613d24f45b54d84f493d16c91a13d24f45b00384f493d16c01a13d24f45b2627cf4900015c5627d1516cf71589f453d16d589f3d24f45b54684f49
noncomputable def c2859trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1b3d13614a56d6cf44685295b401513614a56d6cf44385295b5b3d189f4a56d00544385295b401511a14a56d45b3d294d859516cf0093616545b3dc54d859516cf4a51a16545b3c0246859516cf7151a16545b3c000d8594015189f4a56d
noncomputable def c2859trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 306553290858853) c2859trll c2859trlr
noncomputable def c2859trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x116cf0001998645b3dc56265f916cf0000d98645b3e14a545c916cf4a57195645b3df4a545c916cf0098997e0001400e1452800052627d14a00015589f4528000595c54b0e1516e57153e24000500000b0e45b3c0000649800057168514a
noncomputable def c2859trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6cf4468526e5db3d136149b976cf4627d26e5c01510000db870054657166e1db3d10e149b970054402626dfd16cf7153598645b3d294d661916cf0003598645b3dc546661916cf4a51998645b3c024d6618015171589b7f
noncomputable def c2859trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 306553300294022) c2859trrl c2859trrr
noncomputable def c2859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 92749818908553) c2859trl c2859trr
noncomputable def c2859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21484838725) c2859tl c2859tr
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 34 3 6 0x85295f4a571588026271686536154d84936100d8651a15468491a10068400e15627c989f4a572571695c54d8521a148385289f49294d71534024d0003400094a519c5460091800060000c0000), (unpackWindows 7 3 6 0xf45b1516db3d10054516cf000140000), c2859t⟩
theorem c2859tlll_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tlll.values = true := by
  decide +kernel
theorem c2859tllr_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tllr.values = true := by
  decide +kernel
theorem c2859tll_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 479219566134836) c2859tlll c2859tllr (by decide +kernel) c2859tlll_closed c2859tllr_closed
theorem c2859tlrl_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tlrl.values = true := by
  decide +kernel
theorem c2859tlrr_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tlrr.values = true := by
  decide +kernel
theorem c2859tlr_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 479221665844592) c2859tlrl c2859tlrr (by decide +kernel) c2859tlrl_closed c2859tlrr_closed
theorem c2859tl_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 92749832933948) c2859tll c2859tlr (by decide +kernel) c2859tll_closed c2859tlr_closed
theorem c2859trll_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859trll.values = true := by
  decide +kernel
theorem c2859trlr_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859trlr.values = true := by
  decide +kernel
theorem c2859trl_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 306553290858853) c2859trll c2859trlr (by decide +kernel) c2859trll_closed c2859trlr_closed
theorem c2859trrl_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859trrl.values = true := by
  decide +kernel
theorem c2859trrr_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859trrr.values = true := by
  decide +kernel
theorem c2859trr_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 306553300294022) c2859trrl c2859trrr (by decide +kernel) c2859trrl_closed c2859trrr_closed
theorem c2859tr_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 92749818908553) c2859trl c2859trr (by decide +kernel) c2859trl_closed c2859trr_closed
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21484838725) c2859tl c2859tr (by decide +kernel) c2859tl_closed c2859tr_closed
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 16677573357
noncomputable def c2860tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b53193e4d0054be4f9344b52f93e4d0054c64f9340000f93d450000464f5140000000060005380001804b4e00006000000071514
noncomputable def c2860tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6a5b27c9e95a96800389d000b27c9e94a96c9f27a5000038a8a04002800389d4b5201c64d00000003281000127a8a04a96800389d
noncomputable def c2860tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683261236) c2860tll c2860tlr
noncomputable def c2860trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6a5af93d328002c64f4aa000a01c52a8a96be4f4ca2a5a0000e39a96800038e2a5a38c9e95a968e327a5000a0000e38002be4f4aa
noncomputable def c2860trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12d480036c7015238c9afd2d48e326bf0152000db1c054c9f26bf6a5b193d328a9680714ca6a5a01c53292d4c9f26bf
noncomputable def c2860tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727668028618) c2860trl c2860trr
noncomputable def c2860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685975461) c2860tl c2860tr
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x38ca4f900718c9ef93c0018000), (unpackWindows 6 3 5 0x1a96952d4b5202a40028000), c2860t⟩
theorem c2860tll_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860tll.values = true := by
  decide +kernel
theorem c2860tlr_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860tlr.values = true := by
  decide +kernel
theorem c2860tl_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683261236) c2860tll c2860tlr (by decide +kernel) c2860tll_closed c2860tlr_closed
theorem c2860trl_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860trl.values = true := by
  decide +kernel
theorem c2860trr_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860trr.values = true := by
  decide +kernel
theorem c2860tr_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727668028618) c2860trl c2860trr (by decide +kernel) c2860trl_closed c2860trr_closed
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685975461) c2860tl c2860tr (by decide +kernel) c2860tl_closed c2860tr_closed
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 20517573357
noncomputable def c2861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7fcc0cc43cc3333ccc3f33f0cffc3c0c03c0030f0c3f30f3c00cc
noncomputable def c2861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3ff8f3e33fbc3f3fc8ffd33c8f3d30f433d33f4c3e
noncomputable def c2861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2861tl c2861tr
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2861t⟩
theorem c2861tl_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tl.values = true := by
  decide +kernel
theorem c2861tr_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tr.values = true := by
  decide +kernel
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2861tl c2861tr (by decide +kernel) c2861tl_closed c2861tr_closed
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 21797573357
noncomputable def c2862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcc3e33c8ff2f0fc0f133f43cc00c3c300cc4ffd
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2862t⟩
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  decide +kernel
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 23077573357
noncomputable def c2863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33103c43cc0333cccff33ff0f033f3000c3c30f3c3f0c
noncomputable def c2863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33f8ffefcfcff230f8ffd3cf4cfd33c8f3e
noncomputable def c2863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2863tl c2863tr
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2863t⟩
theorem c2863tl_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863tl.values = true := by
  decide +kernel
theorem c2863tr_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863tr.values = true := by
  decide +kernel
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2863tl c2863tr (by decide +kernel) c2863tl_closed c2863tr_closed
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 163973377
noncomputable def c2864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f1f3303ccff303f0ffc00f000c3c30f3c3c0c
noncomputable def c2864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0cf3e33f8ffe3ff430203f4cfd0ff4c3e
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2864t⟩
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tl.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tr.values = true := by
  decide +kernel
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 227973377
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4fccff33cccf030ccc0f33ff00fc0ff033c003030c3c30f3c0c0c
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33ff80c333f8f3e03f83fe30f830200f83fd03f4cfd3ff433e
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 611973377
noncomputable def c2866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c303030cf3e0c08c3e000ccfd0f300f1f3c0030f0c3f30ffc0ffd
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2866t⟩
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  decide +kernel
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 803973377
noncomputable def c2867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33ff430230f80f130f40cc00c3c300f30cfd
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2867t⟩
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  decide +kernel
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 867973377
noncomputable def c2868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3303ccff33ff000c3c30f3c3c0c
noncomputable def c2868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03ccf3e3ff430230f8cfe
noncomputable def c2868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2868tl c2868tr
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2868t⟩
theorem c2868tl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tl.values = true := by
  decide +kernel
theorem c2868tr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tr.values = true := by
  decide +kernel
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2868tl c2868tr (by decide +kernel) c2868tl_closed c2868tr_closed
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 1251973377
noncomputable def c2869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c08c3e03cc0f100c3c300f30cfd
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2869t⟩
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  decide +kernel
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 100773377
noncomputable def c2870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80030c08cfd3ff4c3e0f33cf0ffc033000c3c30fcc00f1
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2870t⟩
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  decide +kernel
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 228773377
noncomputable def c2871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80030c08ffd0008c3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2871t⟩
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  decide +kernel
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 420773377
noncomputable def c2872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000c30233f4ffd30fbff00f33f3000c3c30f3c00f1
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2872t⟩
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  decide +kernel
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 548773377
noncomputable def c2873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80030c08ffd0008c3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2873t⟩
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  decide +kernel
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 612773377
noncomputable def c2874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000c30233f4ffd30fbff00f33f3000c3c30f3c00f1
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2874t⟩
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  decide +kernel
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 740773377
noncomputable def c2875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303ccffc3c0cfc33f30f3c3c3000c0c303cc03f0
noncomputable def c2875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00ccc3e3cf8cfe33f4ffd03c43f103f4302
noncomputable def c2875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2875tl c2875tr
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2875t⟩
theorem c2875tl_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tl.values = true := by
  decide +kernel
theorem c2875tr_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tr.values = true := by
  decide +kernel
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2875tl c2875tr (by decide +kernel) c2875tl_closed c2875tr_closed
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 1060773377
noncomputable def c2876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c2876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf3e33f8ffe3ff430203c43f133f4c3e
noncomputable def c2876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2876tl c2876tr
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2876t⟩
theorem c2876tl_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tl.values = true := by
  decide +kernel
theorem c2876tr_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tr.values = true := by
  decide +kernel
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2876tl c2876tr (by decide +kernel) c2876tl_closed c2876tr_closed
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 1124773377
noncomputable def c2877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e00cc30233f4ffd30fbff00f33f3000c3c30f3c00f1
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2877t⟩
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  decide +kernel
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 1188773377
noncomputable def c2878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333cf80330308ffd0c08c3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2878t⟩
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  decide +kernel
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 1252773377
noncomputable def c2879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f330f8ffd0c08f3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2879t⟩
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  decide +kernel
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 165573377
noncomputable def c2880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc43ccf033cccff303f03fc0cf000c3c30f3c3ff0
noncomputable def c2880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc33cf8cfe3ff8ffd0cc83fdc3f4cfdcff4c3e
noncomputable def c2880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2880tl c2880tr
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2880t⟩
theorem c2880tl_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tl.values = true := by
  decide +kernel
theorem c2880tr_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tr.values = true := by
  decide +kernel
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2880tl c2880tr (by decide +kernel) c2880tl_closed c2880tr_closed
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 229573377
noncomputable def c2881tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcccf330c0c3fc3ff0f033cf00fc3c3000c0c3033c33f0
noncomputable def c2881tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd3fc7ff103f70f10fc7fcccf30fcc03c73f1
noncomputable def c2881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2881tll c2881tlr
noncomputable def c2881trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e0cfb03efcc803e30f8332ccc8ffd0ff73fdfff4f32
noncomputable def c2881trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3fff8cc3f30fcfecffb0fe3cfbf3e33f8ffe
noncomputable def c2881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2881trl c2881trr
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2881t⟩
theorem c2881tll_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tll.values = true := by
  decide +kernel
theorem c2881tlr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tlr.values = true := by
  decide +kernel
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2881tll c2881tlr (by decide +kernel) c2881tll_closed c2881tlr_closed
theorem c2881trl_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881trl.values = true := by
  decide +kernel
theorem c2881trr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881trr.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2881trl c2881trr (by decide +kernel) c2881trl_closed c2881trr_closed
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 805573377
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f10f30cccf330fccffc03f03fc0cf000c3c30f3c3c0c
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff333f833e3cf8ffe0cc8ffdfff7cfdf0f4cfd0ff4c3e
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 869573377
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03c43f13f33ccc0f33fccffc03f03fc0cf000c3c30f3c3c0c
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3fff8cf3f3fbf3e33f8ffe0cf8c3ef0fbffd0ff4ffd0cc8f3e
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 102373377
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3e3cf803233f4ffd0cc83cc003030cf3c0030f0c3f30ffc00f1
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 166373377
noncomputable def c2885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccff33c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c2885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe030cc3e3cf8cfe33f4ffd0fc403d0cf4332
noncomputable def c2885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2885tl c2885tr
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2885t⟩
theorem c2885tl_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tl.values = true := by
  decide +kernel
theorem c2885tr_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tr.values = true := by
  decide +kernel
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2885tl c2885tr (by decide +kernel) c2885tl_closed c2885tr_closed
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 230373377
noncomputable def c2886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3303ccf030ff0ffc3f0cf3c3f3033c3c3000c0c303cc03f0
noncomputable def c2886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff80c33cf8c3e0cf8cfe0cc83fd3ff40fd03c43f133f403e
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2886t⟩
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  decide +kernel
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 422373377
noncomputable def c2887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80c30cc8cfd3ff4c3e0f33cf0ffc033000c3c30fcc00f1
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2887t⟩
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  decide +kernel
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 550373377
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e030c33233f4ffd30fbff00f33f3000c3c30f3c00f1
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 614373377
noncomputable def c2889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3000c30330f8ffd0cc8f3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2889t⟩
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  decide +kernel
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 742373377
noncomputable def c2890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cf333c0cffc0c0c3c33f30f3c3c3000c0c303cc03f0
noncomputable def c2890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe03ccf3e00f8c3e33f8cfd3ff43f1ff300f103f4332
noncomputable def c2890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2890tl c2890tr
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2890t⟩
theorem c2890tl_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tl.values = true := by
  decide +kernel
theorem c2890tr_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tr.values = true := by
  decide +kernel
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2890tl c2890tr (by decide +kernel) c2890tl_closed c2890tr_closed
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 806373377
noncomputable def c2891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3e3cf8ffd3cf4cfd0cc80f103303ccf3c0030f0c3f30ffc0c3d
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2891t⟩
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  decide +kernel
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 870373377
noncomputable def c2892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc33233f4ffd30fbff00f33f3000c3c30f3c00f1
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2892t⟩
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  decide +kernel
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 1062373377
noncomputable def c2893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c2893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3e33f8ffe3ff433203c43f133f4c3e
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2893t⟩
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tl.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tr.values = true := by
  decide +kernel
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 1126373377
noncomputable def c2894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33f0cf3303ccf3c3ff000c3c30fcc3c0c
noncomputable def c2894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cf8cfe3ff83320fc4cfd3ff4c3e
noncomputable def c2894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2894tl c2894tr
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2894t⟩
theorem c2894tl_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894tl.values = true := by
  decide +kernel
theorem c2894tr_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894tr.values = true := by
  decide +kernel
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2894tl c2894tr (by decide +kernel) c2894tl_closed c2894tr_closed
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 1190373377
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33cf80f30fc8ffd0cc8c3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 1254373377
noncomputable def c2896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f330f8ffd0cc8f3e03c7ff00f33f3000c3c30f3c0cfd
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2896t⟩
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  decide +kernel
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 2659333397
noncomputable def c2897tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30f0ccfc330c3f0000c0f03000fc3c3f0
noncomputable def c2897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc7c0f1f0f3000f1303c40ff1
noncomputable def c2897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c2897tll c2897tlr
noncomputable def c2897tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc3f330f3cc3fff03cfc0cff030cc3c0f033cffbf3fecc0f830fdcc3f4303e0cff83f03
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2897t⟩
theorem c2897tll_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tll.values = true := by
  decide +kernel
theorem c2897tlr_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tlr.values = true := by
  decide +kernel
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c2897tll c2897tlr (by decide +kernel) c2897tll_closed c2897tlr_closed
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tr.values = true := by
  decide +kernel
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 9059333397
noncomputable def c2898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33fccf033f0cf333cf00fc3f3000c3c3003c3ff0
noncomputable def c2898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ccfe3ff83033ff4c3e0fc403d33f4f3e
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2898t⟩
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tl.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tr.values = true := by
  decide +kernel
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 10339333397
noncomputable def c2899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc0f33c0c0fc3ff0fc33f3003c3c3000c0c303cc3cf0
noncomputable def c2899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cffe3cf8cfe0c0cffd00f80fd03c43f133f4c3e
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2899t⟩
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tl.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tr.values = true := by
  decide +kernel
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 1443333397
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c7fcc0f30fcc03c7c0c0fc33f003c0030c0c3c30c3c3ccc
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303fffe0c0fc0ff3fbc3e33fbcfdffc4cfd30f8ffe
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 9123333397
noncomputable def c2901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccff33c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c2901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ccfe3ff83033ff4c3e0fc403d33f4f3e
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2901t⟩
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  decide +kernel
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 10403333397
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccff33f0cffc3c0cf333f30f3c3c3000c0c303cc03f0
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f33f8ffe0c0c03e30f8cfd0fc40fd3ff4f3e
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 14243333397
noncomputable def c2903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3303ccff33ff000c3c30f3c3c0c
noncomputable def c2903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30330fccfe33f4ffd30f8ffe
noncomputable def c2903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2903tl c2903tr
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2903t⟩
theorem c2903tl_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tl.values = true := by
  decide +kernel
theorem c2903tr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tr.values = true := by
  decide +kernel
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2903tl c2903tr (by decide +kernel) c2903tl_closed c2903tr_closed
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 20643333397
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccff33f0c0333cccf3c3ff000c3c30fcc3c0c
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcffe0c0cc3f30f8f3e0fc4cfd3ff4cfe
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
