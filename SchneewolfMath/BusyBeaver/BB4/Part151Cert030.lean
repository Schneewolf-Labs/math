import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2999M : Machine 4 := unpackMachine4 4930292677
noncomputable def c2999tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3333c00cf0c33cf0cf0f330fccc03330000c00330cccc0303c
noncomputable def c2999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3373ccd03334cccdf3337c0cd3c3340cf1fccf000f130337f0cd
noncomputable def c2999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c2999tll c2999tlr
noncomputable def c2999trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cbccf2cc3c8f0f2fc3c8c0f2f03cbc032ff334c0323c0c830f2
noncomputable def c2999trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3cf00ffc03f330fcc0cff033cf3c8fcf2ff3cb300f
noncomputable def c2999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2999trl c2999trr
noncomputable def c2999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2999tl c2999tr
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2999t⟩
theorem c2999tll_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tll.values = true := by
  decide +kernel
theorem c2999tlr_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tlr.values = true := by
  decide +kernel
theorem c2999tl_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c2999tll c2999tlr (by decide +kernel) c2999tll_closed c2999tlr_closed
theorem c2999trl_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999trl.values = true := by
  decide +kernel
theorem c2999trr_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999trr.values = true := by
  decide +kernel
theorem c2999tr_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2999trl c2999trr (by decide +kernel) c2999trl_closed c2999trr_closed
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2999tl c2999tr (by decide +kernel) c2999tl_closed c2999tr_closed
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 6210292677
noncomputable def c3000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3c03c433c00c0c3cf0f0f3c
noncomputable def c3000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033f0cccf23337ccdf0cbcf2
noncomputable def c3000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3000tl c3000tr
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3000t⟩
theorem c3000tl_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tl.values = true := by
  decide +kernel
theorem c3000tr_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tr.values = true := by
  decide +kernel
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3000tl c3000tr (by decide +kernel) c3000tl_closed c3000tr_closed
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 8770292677
noncomputable def c3001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f33cbccdf0cbcf203c4f3cfcf3c3c00c0c3c0cf0ccd
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3001t⟩
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001t.values = true := by
  decide +kernel
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 10050292677
noncomputable def c3002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3cf3f3c03c7c3c00c003c30f033c
noncomputable def c3002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cfc323337ccd30c8cf2
noncomputable def c3002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3002tl c3002tr
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3002t⟩
theorem c3002tl_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002tl.values = true := by
  decide +kernel
theorem c3002tr_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002tr.values = true := by
  decide +kernel
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3002tl c3002tr (by decide +kernel) c3002tl_closed c3002tr_closed
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 12610292677
noncomputable def c3003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c03333cbcf2f0cfccd03c4ccd3cf003030f033cfcf3c32
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3003t⟩
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003t.values = true := by
  decide +kernel
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 15170292677
noncomputable def c3004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33cbccdf0cbcf203c4f3cfcf0c3c00c3c300cf0ccd
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3004t⟩
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004t.values = true := by
  decide +kernel
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 16450292677
noncomputable def c3005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc33f0c8ccdf334cf2f0c4f3cfcf0c3c00c3c300cf00f1
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3005t⟩
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005t.values = true := by
  decide +kernel
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 17730292677
noncomputable def c3006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccf2f337c32f3cbf3c03c433c00c0c3c3cf0ccd
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3006t⟩
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006t.values = true := by
  decide +kernel
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 19010292677
noncomputable def c3007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccf2f337c32f3cbf3c03c433c00c0c3c3cf0ccd
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3007t⟩
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007t.values = true := by
  decide +kernel
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 22850292677
noncomputable def c3008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccf2f337c32f3cbf3c03c433c00c0c3c3cf0ccd
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3008t⟩
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 1) c3008t.values = true := by
  decide +kernel
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 1093508677
noncomputable def c3009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4cfcf3f00f1c3c0c3c00c303003c3c3c
noncomputable def c3009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc30e3c3bf0ef337c323fc7ff13337c0e
noncomputable def c3009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3009tl c3009tr
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3009t⟩
theorem c3009tl_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tl.values = true := by
  decide +kernel
theorem c3009tr_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tr.values = true := by
  decide +kernel
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3009tl c3009tr (by decide +kernel) c3009tl_closed c3009tr_closed
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 1096708677
noncomputable def c3010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3bc330c3b30e3c38ccdf3340f100c0c3cc3c7c32
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3010t⟩
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010t.values = true := by
  decide +kernel
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 1103108677
noncomputable def c3011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f133f3cfc00c0c3cf0f00f1
noncomputable def c3011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf033f0cc0f30c38f0ef337c32f03bf0e
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3011t⟩
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011tl.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011tr.values = true := by
  decide +kernel
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 1109508677
noncomputable def c3012tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc8fc320ccc8ffcd3cf343fcd3c0c8fccd003c4f0cd030f00030030c0303c0f0f033cd
noncomputable def c3012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcff3f33ffcffcf3fc3ccfcf33cfcfff33ff0cff3330fc38ff320cc380f0efc0ccf0f3
noncomputable def c3012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c3012tl c3012tr
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3012t⟩
theorem c3012tl_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tl.values = true := by
  decide +kernel
theorem c3012tr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tr.values = true := by
  decide +kernel
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c3012tl c3012tr (by decide +kernel) c3012tl_closed c3012tr_closed
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 1128708677
noncomputable def c3013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ef0cc33ef337c323cf8cf1f3c7c3c00c0c3c03c4ccd
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3013t⟩
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013t.values = true := by
  decide +kernel
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 1141508677
noncomputable def c3014t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0ccf0320ccf800f1000c0303c033f0f0cd
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c3014t⟩
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014t.values = true := by
  decide +kernel
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 1144708677
noncomputable def c3015t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc3cf30cfcff03303cc8333e0c3ccf03200f340fcd3c33400300c0f000f1033340332
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c3015t⟩
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 2) c3015t.values = true := by
  decide +kernel
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 3650316677
noncomputable def c3016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff0cc30fcc3cccdf3340f100c0c3cc3c7c32
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3016t⟩
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016t.values = true := by
  decide +kernel
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 4930316677
noncomputable def c3017tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c73cf13f3c7ccf1c33c4ccf10f3c700f1fccf000f1cccf000300c0f0333c3ccf00cf1
noncomputable def c3017tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf2f00c8f032ff3373ccd3f334c032f33370ccd33337f0cdf0334f0cd033343ccd
noncomputable def c3017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3017tll c3017tlr
noncomputable def c3017trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33300ccf0333cc0ccfcf2ff3cbf033333c80cf2c33c8f0f2303cbc0f2fc3cbccf2
noncomputable def c3017trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30fccc3cf30ff0c3f030f30c3c330ffc03c300fcc03cf3330cccf3333fcccc030f
noncomputable def c3017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c3017trl c3017trr
noncomputable def c3017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c3017tl c3017tr
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3017t⟩
theorem c3017tll_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tll.values = true := by
  decide +kernel
theorem c3017tlr_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tlr.values = true := by
  decide +kernel
theorem c3017tl_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3017tll c3017tlr (by decide +kernel) c3017tll_closed c3017tlr_closed
theorem c3017trl_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017trl.values = true := by
  decide +kernel
theorem c3017trr_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017trr.values = true := by
  decide +kernel
theorem c3017tr_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c3017trl c3017trr (by decide +kernel) c3017trl_closed c3017trr_closed
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c3017tl c3017tr (by decide +kernel) c3017tl_closed c3017tr_closed
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 8770316677
noncomputable def c3018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8fcd3337ccdff34f3cfcf0c3c00c003cf0f00f1
noncomputable def c3018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0ff03c30ffc3ff33f3cfff2fccbcf2f0cfff3
noncomputable def c3018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3018tl c3018tr
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3018t⟩
theorem c3018tl_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tl.values = true := by
  decide +kernel
theorem c3018tr_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tr.values = true := by
  decide +kernel
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3018tl c3018tr (by decide +kernel) c3018tl_closed c3018tr_closed
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 10050316677
noncomputable def c3019tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4c3c00c0c303cc0f3c
noncomputable def c3019tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340cdf034f0dfc34ccd
noncomputable def c3019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3019tll c3019tlr
noncomputable def c3019trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc333fccc033fccbcf2ffcbc33
noncomputable def c3019trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f003cc0ff03cf0f
noncomputable def c3019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3019trl c3019trr
noncomputable def c3019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3019tl c3019tr
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3019t⟩
theorem c3019tll_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tll.values = true := by
  decide +kernel
theorem c3019tlr_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tlr.values = true := by
  decide +kernel
theorem c3019tl_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3019tll c3019tlr (by decide +kernel) c3019tll_closed c3019tlr_closed
theorem c3019trl_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019trl.values = true := by
  decide +kernel
theorem c3019trr_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019trr.values = true := by
  decide +kernel
theorem c3019tr_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3019trl c3019trr (by decide +kernel) c3019trl_closed c3019trr_closed
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3019tl c3019tr (by decide +kernel) c3019tl_closed c3019tr_closed
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 12610316677
noncomputable def c3020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff2ff37c32fcc8ccdf334f3c00c0c3c03c4fcd
noncomputable def c3020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf0c3cf0ffc3c00f303fcf3f0cff33ffcfc0f
noncomputable def c3020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3020tl c3020tr
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3020t⟩
theorem c3020tl_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tl.values = true := by
  decide +kernel
theorem c3020tr_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tr.values = true := by
  decide +kernel
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3020tl c3020tr (by decide +kernel) c3020tl_closed c3020tr_closed
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 16450316677
noncomputable def c3021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc33f337c320cfccf1f3c7c3c00c0c3c03c4ccd
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3021t⟩
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021t.values = true := by
  decide +kernel
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 17730316677
noncomputable def c3022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3ff3cbc330cffccdf0c80f100c0c3c3334cf2
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3022t⟩
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022t.values = true := by
  decide +kernel
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 19010316677
noncomputable def c3023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffcbc323f37fcdfcc8ccdf334f3c00c0c3c03c43cd
noncomputable def c3023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cfcf3ffcfcff3ffcccf30ccff33f3cfc3f
noncomputable def c3023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3023tl c3023tr
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3023t⟩
theorem c3023tl_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tl.values = true := by
  decide +kernel
theorem c3023tr_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tr.values = true := by
  decide +kernel
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3023tl c3023tr (by decide +kernel) c3023tl_closed c3023tr_closed
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 22850316677
noncomputable def c3024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf23f37fcdf0c80cd3334f3c00c0c3c03c7ccd
noncomputable def c3024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc33f3cfff3ff3cfff3f0cc333fccfc3f
noncomputable def c3024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3024tl c3024tr
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3024t⟩
theorem c3024tl_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tl.values = true := by
  decide +kernel
theorem c3024tr_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tr.values = true := by
  decide +kernel
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3024tl c3024tr (by decide +kernel) c3024tl_closed c3024tr_closed
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 1093572677
noncomputable def c3025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccccef338c3233f7cfdf0c80f13ff3ffc0ff0030c0f0c3ccff30f1
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3025t⟩
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  decide +kernel
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 1096772677
noncomputable def c3026tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c3026tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4ffcf3f03fccff3ffc
noncomputable def c3026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3026tll c3026tlr
noncomputable def c3026trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fd3fc7ff1c0f70fd
noncomputable def c3026trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38ccefff7c32f03bcce
noncomputable def c3026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3026trl c3026trr
noncomputable def c3026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3026tl c3026tr
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3026t⟩
theorem c3026tll_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tll.values = true := by
  decide +kernel
theorem c3026tlr_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tlr.values = true := by
  decide +kernel
theorem c3026tl_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3026tll c3026tlr (by decide +kernel) c3026tll_closed c3026tlr_closed
theorem c3026trl_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026trl.values = true := by
  decide +kernel
theorem c3026trr_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026trr.values = true := by
  decide +kernel
theorem c3026tr_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3026trl c3026trr (by decide +kernel) c3026trl_closed c3026trr_closed
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3026tl c3026tr (by decide +kernel) c3026tl_closed c3026tr_closed
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 1099972677
noncomputable def c3027tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fc3fc3ff000c03f0cfc0c3c
noncomputable def c3027tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ff103f70fd0fc73f1fff00f1c3c4ff1
noncomputable def c3027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3027tll c3027tlr
noncomputable def c3027trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bc32003b00efff40320ff73fd3ff7032
noncomputable def c3027trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333f3bfce30cc3cec338ccef33b3ce
noncomputable def c3027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3027trl c3027trr
noncomputable def c3027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3027tl c3027tr
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3027t⟩
theorem c3027tll_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027tll.values = true := by
  decide +kernel
theorem c3027tlr_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027tlr.values = true := by
  decide +kernel
theorem c3027tl_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3027tll c3027tlr (by decide +kernel) c3027tll_closed c3027tlr_closed
theorem c3027trl_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027trl.values = true := by
  decide +kernel
theorem c3027trr_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027trr.values = true := by
  decide +kernel
theorem c3027tr_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3027trl c3027trr (by decide +kernel) c3027trl_closed c3027trr_closed
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3027tl c3027tr (by decide +kernel) c3027tl_closed c3027tr_closed
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 1112772677
noncomputable def c3028tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc003c40cfc0f3f033fc0f0f000fc000c000f00c0f030fc
noncomputable def c3028tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffd3c0c8f0fd3f3f4f3fd0f0f4333d000f4303d030f43f3d
noncomputable def c3028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c3028tll c3028tlr
noncomputable def c3028trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0e3c338330e3cc383f0e3c0383c0e3ccc8ff320c038fc0e
noncomputable def c3028trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcff0f3ff3cff3f3ff0cff3333cf38ffcefc0cfff33
noncomputable def c3028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c3028trl c3028trr
noncomputable def c3028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c3028tl c3028tr
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3028t⟩
theorem c3028tll_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tll.values = true := by
  decide +kernel
theorem c3028tlr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tlr.values = true := by
  decide +kernel
theorem c3028tl_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c3028tll c3028tlr (by decide +kernel) c3028tll_closed c3028tlr_closed
theorem c3028trl_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028trl.values = true := by
  decide +kernel
theorem c3028trr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028trr.values = true := by
  decide +kernel
theorem c3028tr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c3028trl c3028trr (by decide +kernel) c3028trl_closed c3028trr_closed
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c3028tl c3028tr (by decide +kernel) c3028tl_closed c3028tr_closed
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 1115972677
noncomputable def c3029tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc43ffc003c43c3c000c003f00c0f033fc
noncomputable def c3029tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc8f0323f0c8fffd3c3f4fcfd3cff40032
noncomputable def c3029tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c3029tll c3029tlr
noncomputable def c3029trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccf3ce3ff38f0ce03038330e0fc38fcce
noncomputable def c3029trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcffcf3fcfcfff330f0cffc33fcccff0f3
noncomputable def c3029tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c3029trl c3029trr
noncomputable def c3029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c3029tl c3029tr
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3029t⟩
theorem c3029tll_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029tll.values = true := by
  decide +kernel
theorem c3029tlr_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029tlr.values = true := by
  decide +kernel
theorem c3029tl_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c3029tll c3029tlr (by decide +kernel) c3029tll_closed c3029tlr_closed
theorem c3029trl_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029trl.values = true := by
  decide +kernel
theorem c3029trr_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029trr.values = true := by
  decide +kernel
theorem c3029tr_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c3029trl c3029trr (by decide +kernel) c3029trl_closed c3029trr_closed
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c3029tl c3029tr (by decide +kernel) c3029tl_closed c3029tr_closed
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 1125572677
noncomputable def c3030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc3233f7cfd33f8ffcfff3c3c00c0c3c0ff00f1
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3030t⟩
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030t.values = true := by
  decide +kernel
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 1128772677
noncomputable def c3031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c3030f3cfc
noncomputable def c3031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc32f0f4cfdf3f7c3e
noncomputable def c3031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3031tl c3031tr
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3031t⟩
theorem c3031tl_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tl.values = true := by
  decide +kernel
theorem c3031tr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tr.values = true := by
  decide +kernel
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3031tl c3031tr (by decide +kernel) c3031tl_closed c3031tr_closed
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 1131972677
noncomputable def c3032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc3ef3f7c3233fbffc03c43fc00c0c3c3ff0cfd
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3032t⟩
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  decide +kernel
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 1141572677
noncomputable def c3033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc33f3f7c3233fbffc03c43fc00c0c3c3ff0cfd
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3033t⟩
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033t.values = true := by
  decide +kernel
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 1144772677
noncomputable def c3034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f03fc00c03f030f0ffc
noncomputable def c3034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfe3ffbffef0cbc3e0ff4ffdfff4cfe
noncomputable def c3034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3034tl c3034tr
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3034t⟩
theorem c3034tl_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tl.values = true := by
  decide +kernel
theorem c3034tr_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tr.values = true := by
  decide +kernel
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3034tl c3034tr (by decide +kernel) c3034tl_closed c3034tr_closed
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 1093580677
noncomputable def c3035tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f30fc33f0c3c00c3030c0f3c3c
noncomputable def c3035tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f13ff3ffc03c4cf1
noncomputable def c3035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c3035tll c3035tlr
noncomputable def c3035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfceff38cce303bc0ef338c323ff7ffd0ff7ff133f7cfdcff7c32
noncomputable def c3035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3035tl c3035tr
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3035t⟩
theorem c3035tll_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tll.values = true := by
  decide +kernel
theorem c3035tlr_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tlr.values = true := by
  decide +kernel
theorem c3035tl_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c3035tll c3035tlr (by decide +kernel) c3035tll_closed c3035tlr_closed
theorem c3035tr_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tr.values = true := by
  decide +kernel
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3035tl c3035tr (by decide +kernel) c3035tl_closed c3035tr_closed
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 1096780677
noncomputable def c3036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f1f3c43f1c3c703103c4cf13ff0cfcf3f0c3c00c0c30f0f3ffc
noncomputable def c3036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f33bfcef0c8ffdfff7c0e0ff4cfdf3f40fdffc703dc3f73fd
noncomputable def c3036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3036tl c3036tr
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3036t⟩
theorem c3036tl_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tl.values = true := by
  decide +kernel
theorem c3036tr_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tr.values = true := by
  decide +kernel
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3036tl c3036tr (by decide +kernel) c3036tl_closed c3036tr_closed
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 1099980677
noncomputable def c3037tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ffc03c7cfc00c0c3c33f0ffc
noncomputable def c3037tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdcfc4ff1ffc70fd
noncomputable def c3037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3037tll c3037tlr
noncomputable def c3037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffce30cc3cec33bccecf3bc0e003b00ec0c8ffdfff4032f0c80ce
noncomputable def c3037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3037tl c3037tr
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3037t⟩
theorem c3037tll_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tll.values = true := by
  decide +kernel
theorem c3037tlr_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tlr.values = true := by
  decide +kernel
theorem c3037tl_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3037tll c3037tlr (by decide +kernel) c3037tll_closed c3037tlr_closed
theorem c3037tr_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tr.values = true := by
  decide +kernel
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3037tl c3037tr (by decide +kernel) c3037tl_closed c3037tr_closed
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 1112780677
noncomputable def c3038tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc43ffc003c403f10c3f03cfc000c0303c0f0f033fc
noncomputable def c3038tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff4fcfd0cff4f3fd003f4f0fd0f0f4333d0fcf40cfd
noncomputable def c3038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c3038tll c3038tlr
noncomputable def c3038trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c338fc0e3cc38ff0e3ccc8ff323fff4f0323f0c8f00e
noncomputable def c3038trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcff0f3ff3cff3f3ff0cff3333cf38ffcefc0cfff33
noncomputable def c3038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c3038trl c3038trr
noncomputable def c3038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c3038tl c3038tr
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3038t⟩
theorem c3038tll_closed : every (GhostNGram.checkLocal c3038M c3038S 2) c3038tll.values = true := by
  decide +kernel
theorem c3038tlr_closed : every (GhostNGram.checkLocal c3038M c3038S 2) c3038tlr.values = true := by
  decide +kernel
theorem c3038tl_closed : every (GhostNGram.checkLocal c3038M c3038S 2) c3038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c3038tll c3038tlr (by decide +kernel) c3038tll_closed c3038tlr_closed
theorem c3038trl_closed : every (GhostNGram.checkLocal c3038M c3038S 2) c3038trl.values = true := by
  decide +kernel
theorem c3038trr_closed : every (GhostNGram.checkLocal c3038M c3038S 2) c3038trr.values = true := by
  decide +kernel
theorem c3038tr_closed : every (GhostNGram.checkLocal c3038M c3038S 2) c3038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c3038trl c3038trr (by decide +kernel) c3038trl_closed c3038trr_closed
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 2) c3038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c3038tl c3038tr (by decide +kernel) c3038tl_closed c3038tr_closed
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 1115980677
noncomputable def c3039tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1003f43ffc003c403f10c3f03cfc000c0303c0f0f033fc
noncomputable def c3039tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3323fcc800323c0c8fc3203ff43ffd3f3f433fd3cff4fffd
noncomputable def c3039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3039tll c3039tlr
noncomputable def c3039trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0ce3f338f30e0fc38ff0e0f038fc0e0c038f00e03038330e
noncomputable def c3039trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf30f0cffc333ff383033fc0cff333
noncomputable def c3039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c3039trl c3039trr
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3039t⟩
theorem c3039tll_closed : every (GhostNGram.checkLocal c3039M c3039S 2) c3039tll.values = true := by
  decide +kernel
theorem c3039tlr_closed : every (GhostNGram.checkLocal c3039M c3039S 2) c3039tlr.values = true := by
  decide +kernel
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 2) c3039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3039tll c3039tlr (by decide +kernel) c3039tll_closed c3039tlr_closed
theorem c3039trl_closed : every (GhostNGram.checkLocal c3039M c3039S 2) c3039trl.values = true := by
  decide +kernel
theorem c3039trr_closed : every (GhostNGram.checkLocal c3039M c3039S 2) c3039trr.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 2) c3039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c3039trl c3039trr (by decide +kernel) c3039trl_closed c3039trr_closed
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 2) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 1125580677
noncomputable def c3040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c3040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3040t⟩
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tl.values = true := by
  decide +kernel
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tr.values = true := by
  decide +kernel
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 1128780677
noncomputable def c3041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4cfc00c3c3030f0ffc
noncomputable def c3041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3041t⟩
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tl.values = true := by
  decide +kernel
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tr.values = true := by
  decide +kernel
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 1131980677
noncomputable def c3042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcfefffbc323ff7ffdf0fbcfd0fc4cfd3ff003030f0cfc03c43fd
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3042t⟩
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  decide +kernel
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 1141580677
noncomputable def c3043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfff00f10fc7cfc00c0c3c33f0ffc
noncomputable def c3043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfefffbc320ff4ffdfff7c3e
noncomputable def c3043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3043tl c3043tr
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3043t⟩
theorem c3043tl_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tl.values = true := by
  decide +kernel
theorem c3043tr_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tr.values = true := by
  decide +kernel
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3043tl c3043tr (by decide +kernel) c3043tl_closed c3043tr_closed
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 1144780677
noncomputable def c3044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcfefffbc323ff7ffdf0fbcfd0fc4cfd3ff003030f0cfc03c43fd
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3044t⟩
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044t.values = true := by
  decide +kernel
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 1093588677
noncomputable def c3045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3f00f1c3c7c3c00c303030f00fc
noncomputable def c3045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf38fceff38c0e33f7cfdf0c83ce
noncomputable def c3045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3045tl c3045tr
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3045t⟩
theorem c3045tl_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tl.values = true := by
  decide +kernel
theorem c3045tr_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tr.values = true := by
  decide +kernel
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3045tl c3045tr (by decide +kernel) c3045tl_closed c3045tr_closed
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 1125588677
noncomputable def c3046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ffbc32f0f8ffe33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3046t⟩
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  decide +kernel
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 1128788677
noncomputable def c3047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffe33f7cfd00c0c3c03c7c32
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3047t⟩
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  decide +kernel
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 1131988677
noncomputable def c3048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0cc3fe33fbcfe3ffbcfdf0c80f100c0c3c33f7c3e
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3048t⟩
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048t.values = true := by
  decide +kernel
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 1141588677
noncomputable def c3049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c03f030f03fc
noncomputable def c3049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8cfef3f7c32f0fbcfe
noncomputable def c3049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3049tl c3049tr
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3049t⟩
theorem c3049tl_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tl.values = true := by
  decide +kernel
theorem c3049tr_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tr.values = true := by
  decide +kernel
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3049tl c3049tr (by decide +kernel) c3049tl_closed c3049tr_closed
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 6210396677
noncomputable def c3050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cf003c0cf0f3c033f3f7c32c3c403030f00f133f7c33
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3050t⟩
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050t.values = true := by
  decide +kernel
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 8770396677
noncomputable def c3051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cbf323ff4cfdf3f7ffdfcf033c3cf0c3c00c0330f0f00f1
noncomputable def c3051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccff03ff0f0f3ff33f3cfff2f3c8ff2f0cfff3
noncomputable def c3051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3051tl c3051tr
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3051t⟩
theorem c3051tl_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051tl.values = true := by
  decide +kernel
theorem c3051tr_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051tr.values = true := by
  decide +kernel
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3051tl c3051tr (by decide +kernel) c3051tl_closed c3051tr_closed
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 12610396677
noncomputable def c3052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc33f3cbc32fccbff23ff4cfdf3f4f3c00c0c3c03c7ffd
noncomputable def c3052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf3c3ff0f0f3cc0ff03fff3fccfcf3003c30f
noncomputable def c3052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c3052tl c3052tr
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3052t⟩
theorem c3052tl_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tl.values = true := by
  decide +kernel
theorem c3052tr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tr.values = true := by
  decide +kernel
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c3052tl c3052tr (by decide +kernel) c3052tl_closed c3052tr_closed
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 16450396677
noncomputable def c3053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc330ffcfff33f7cfd00c0c3c03c7c32
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3053t⟩
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053t.values = true := by
  decide +kernel
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 19010396677
noncomputable def c3054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfdf0c80f100c0c3c33f7c33
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3054t⟩
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054t.values = true := by
  decide +kernel
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 1160772677
noncomputable def c3055tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c3055tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c3055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3055tll c3055tlr
noncomputable def c3055trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703dcfc4ff1ffc40fd
noncomputable def c3055trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38ccefff7c32f03bcce
noncomputable def c3055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3055trl c3055trr
noncomputable def c3055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3055tl c3055tr
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3055t⟩
theorem c3055tll_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tll.values = true := by
  decide +kernel
theorem c3055tlr_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tlr.values = true := by
  decide +kernel
theorem c3055tl_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3055tll c3055tlr (by decide +kernel) c3055tll_closed c3055tlr_closed
theorem c3055trl_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055trl.values = true := by
  decide +kernel
theorem c3055trr_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055trr.values = true := by
  decide +kernel
theorem c3055tr_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3055trl c3055trr (by decide +kernel) c3055trl_closed c3055trr_closed
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3055tl c3055tr (by decide +kernel) c3055tl_closed c3055tr_closed
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 2453444677
noncomputable def c3056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf3c3c00c303030f033c
noncomputable def c3056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fccef0cfcf2f3c7c3233c8cce
noncomputable def c3056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3056tl c3056tr
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3056t⟩
theorem c3056tl_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tl.values = true := by
  decide +kernel
theorem c3056tr_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tr.values = true := by
  decide +kernel
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3056tl c3056tr (by decide +kernel) c3056tl_closed c3056tr_closed
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 6293444677
noncomputable def c3057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0ff33bcf2333b033f0cbf3c03c433c00c0c3c3cf0cf2
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3057t⟩
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  decide +kernel
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 8853444677
noncomputable def c3058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f3338cf2f3cbcce03c4f3cfcf3c3c00c0c3c0cf3c32
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3058t⟩
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  decide +kernel
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 11413444677
noncomputable def c3059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323cf3f3c03c7c3c00c003c30f033c
noncomputable def c3059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fccef0cfc0e33cbcf23038cce
noncomputable def c3059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3059tl c3059tr
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3059t⟩
theorem c3059tl_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tl.values = true := by
  decide +kernel
theorem c3059tr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tr.values = true := by
  decide +kernel
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3059tl c3059tr (by decide +kernel) c3059tl_closed c3059tr_closed
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 12693444677
noncomputable def c3060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80f1f0c8f3c00c0c3c0cf3f3c
noncomputable def c3060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c033f3c8ccef33bc33
noncomputable def c3060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3060tl c3060tr
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3060t⟩
theorem c3060tl_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060tl.values = true := by
  decide +kernel
theorem c3060tr_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060tr.values = true := by
  decide +kernel
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3060tl c3060tr (by decide +kernel) c3060tl_closed c3060tr_closed
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 17813444677
noncomputable def c3061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccce33cbcf2f33bf3c03c433c00c0c3c3cf3c32
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3061t⟩
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  decide +kernel
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 19093444677
noncomputable def c3062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccce33cbcf2f33bf3c03c433c00c0c3c3cf3c32
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3062t⟩
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  decide +kernel
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 21653444677
noncomputable def c3063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f3c33f033c00c0c3cf0f0f3c
noncomputable def c3063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffccef0cfc0ef0c8cf2f3c8cce
noncomputable def c3063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3063tl c3063tr
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3063t⟩
theorem c3063tl_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063tl.values = true := by
  decide +kernel
theorem c3063tr_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063tr.values = true := by
  decide +kernel
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3063tl c3063tr (by decide +kernel) c3063tl_closed c3063tr_closed
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 24213444677
noncomputable def c3064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccce33cbcf2f33bf3c03c433c00c0c3c3cf3c32
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3064t⟩
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064t.values = true := by
  decide +kernel
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 25493444677
noncomputable def c3065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fcbc3233cbcf23cf3f3c00c0c3c0cf00f1
noncomputable def c3065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f333bccef0cccff
noncomputable def c3065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3065tl c3065tr
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3065t⟩
theorem c3065tl_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tl.values = true := by
  decide +kernel
theorem c3065tr_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tr.values = true := by
  decide +kernel
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3065tl c3065tr (by decide +kernel) c3065tl_closed c3065tr_closed
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 1176652677
noncomputable def c3066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f1f3f00f133c4c3cf0f00f000c3030c3c0cfc
noncomputable def c3066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0cfc32f038cce0c34f0dffc4c0df037f0d
noncomputable def c3066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3066tl c3066tr
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3066t⟩
theorem c3066tl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tl.values = true := by
  decide +kernel
theorem c3066tr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tr.values = true := by
  decide +kernel
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3066tl c3066tr (by decide +kernel) c3066tl_closed c3066tr_closed
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 1176660677
noncomputable def c3067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bc33fc37c32333830dcc340f100c0c3cc3c4f0d
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3067t⟩
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  decide +kernel
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 1176692677
noncomputable def c3068tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3383f323fcc833323c0c8fc323ccc80f0d003c4330d030f00030030c0303c0f0f03f0d
noncomputable def c3068tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcff3f33ffcffcf3fc3ccfcf33cfcfff33ff0cff3333ff3833ce3cf383fcefc0ccf0f3
noncomputable def c3068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c3068tl c3068tr
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3068t⟩
theorem c3068tl_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tl.values = true := by
  decide +kernel
theorem c3068tr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tr.values = true := by
  decide +kernel
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c3068tl c3068tr (by decide +kernel) c3068tl_closed c3068tr_closed
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 1176732677
noncomputable def c3069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433df3f00f130f4c3cf0f0cf000c3c30f3c0cfc
noncomputable def c3069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0cfc32f038cce0ff4ffdfcf4cfdf3f7ffd
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3069t⟩
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tl.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tr.values = true := by
  decide +kernel
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 1176740677
noncomputable def c3070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0cfc323cf7f3d3338cf1f3c7c3c00c0c3c03c433d
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3070t⟩
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070t.values = true := by
  decide +kernel
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 1176772677
noncomputable def c3071tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc40cfc0f3f000f10f0f000fc000c000f00c0f030fc
noncomputable def c3071tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff323c0c8fc323ccc8333d0c0f40c3d0f0f43f3d
noncomputable def c3071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c3071tll c3071tlr
noncomputable def c3071trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcce0fc38ff0e3c338330e3c0383c0e3f038f30e
noncomputable def c3071trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3fc3cffcf3fcfcff3333ff3bf033ff0cfff33
noncomputable def c3071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c3071trl c3071trr
noncomputable def c3071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c3071tl c3071tr
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3071t⟩
theorem c3071tll_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tll.values = true := by
  decide +kernel
theorem c3071tlr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tlr.values = true := by
  decide +kernel
theorem c3071tl_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c3071tll c3071tlr (by decide +kernel) c3071tll_closed c3071tlr_closed
theorem c3071trl_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071trl.values = true := by
  decide +kernel
theorem c3071trr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071trr.values = true := by
  decide +kernel
theorem c3071tr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c3071trl c3071trr (by decide +kernel) c3071trl_closed c3071trr_closed
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c3071tl c3071tr (by decide +kernel) c3071tl_closed c3071tr_closed
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 1176780677
noncomputable def c3072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc8f0323f0c800fd0ccf43f3d033f4303d003c403f10c3f000300c0f03c3c0f3f03c3d
noncomputable def c3072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcffcf3fcfcfff33ff0cff333fc3ccffce3f338f3ce3fc38f00e3f038f30e3c33bf033
noncomputable def c3072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c3072tl c3072tr
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3072t⟩
theorem c3072tl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tl.values = true := by
  decide +kernel
theorem c3072tr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tr.values = true := by
  decide +kernel
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c3072tl c3072tr (by decide +kernel) c3072tl_closed c3072tr_closed
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 3743044677
noncomputable def c3073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff0cc30fcc3fc3233380f100c0c3cc3c7cce
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3073t⟩
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073t.values = true := by
  decide +kernel
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 8863044677
noncomputable def c3074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2ffc8f3230cbc32fcc8f3cfcf0c3c00c003cf0f00f1
noncomputable def c3074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0ff03c30ffc3ff33f3cffcef338fcef0cfff3
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3074t⟩
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tl.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tr.values = true := by
  decide +kernel
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 16543044677
noncomputable def c3075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc33333bcce0cfccf1f3c7c3c00c0c3c03c7c32
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3075t⟩
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  decide +kernel
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 21663044677
noncomputable def c3076tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfcf3f0f3c00c00f030f00fc
noncomputable def c3076tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bff2303bf3203c43f1f0cbcf2
noncomputable def c3076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3076tll c3076tlr
noncomputable def c3076trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fcccfcefc38ccef33bfce
noncomputable def c3076trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f00fcc3ff0fcf3f
noncomputable def c3076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3076trl c3076trr
noncomputable def c3076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3076tl c3076tr
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3076t⟩
theorem c3076tll_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tll.values = true := by
  decide +kernel
theorem c3076tlr_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tlr.values = true := by
  decide +kernel
theorem c3076tl_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3076tll c3076tlr (by decide +kernel) c3076tll_closed c3076tlr_closed
theorem c3076trl_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076trl.values = true := by
  decide +kernel
theorem c3076trr_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076trr.values = true := by
  decide +kernel
theorem c3076tr_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3076trl c3076trr (by decide +kernel) c3076trl_closed c3076trr_closed
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3076tl c3076tr (by decide +kernel) c3076tl_closed c3076tr_closed
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 1192708677
noncomputable def c3077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334cf1f3c7c0df0f3c3100c3c3030f00f1
noncomputable def c3077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fcf8cfef3f833ef0c8c3ef0f8f3e
noncomputable def c3077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3077tl c3077tr
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3077t⟩
theorem c3077tl_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077tl.values = true := by
  decide +kernel
theorem c3077tr_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077tr.values = true := by
  decide +kernel
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3077tl c3077tr (by decide +kernel) c3077tl_closed c3077tr_closed
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 1192772677
noncomputable def c3078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c3030f3cfc
noncomputable def c3078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc32f0f4cfdf3f7c3e
noncomputable def c3078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3078tl c3078tr
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3078t⟩
theorem c3078tl_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tl.values = true := by
  decide +kernel
theorem c3078tr_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tr.values = true := by
  decide +kernel
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3078tl c3078tr (by decide +kernel) c3078tl_closed c3078tr_closed
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 1192780677
noncomputable def c3079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c3079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333fbcfefffbc320ff4ffdfff7c3e
noncomputable def c3079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3079tl c3079tr
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3079t⟩
theorem c3079tl_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079tl.values = true := by
  decide +kernel
theorem c3079tr_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079tr.values = true := by
  decide +kernel
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3079tl c3079tr (by decide +kernel) c3079tl_closed c3079tr_closed
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 1205444677
noncomputable def c3080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3233fbcfe3ff3ffc00c0c3c0ff00f1
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3080t⟩
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 1) c3080t.values = true := by
  decide +kernel
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 1208652677
noncomputable def c3081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f103340fc00c003c30f30fc
noncomputable def c3081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfef3f8c32cf34fcdff37c32
noncomputable def c3081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3081tl c3081tr
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3081t⟩
theorem c3081tl_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081tl.values = true := by
  decide +kernel
theorem c3081tr_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081tr.values = true := by
  decide +kernel
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3081tl c3081tr (by decide +kernel) c3081tl_closed c3081tr_closed
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 1208660677
noncomputable def c3082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1003403100c0c3030f00f1
noncomputable def c3082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbfcd0f373cd3f37c32
noncomputable def c3082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3082tl c3082tr
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3082t⟩
theorem c3082tl_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082tl.values = true := by
  decide +kernel
theorem c3082tr_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082tr.values = true := by
  decide +kernel
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3082tl c3082tr (by decide +kernel) c3082tl_closed c3082tr_closed
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 1208668677
noncomputable def c3083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4ccdf3c43f13fc7cfc03c7c3c00c0c3c33f0cf1
noncomputable def c3083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0cc0fec3f8cfef0cb03e0f34fcdff37c3e
noncomputable def c3083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3083tl c3083tr
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3083t⟩
theorem c3083tl_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tl.values = true := by
  decide +kernel
theorem c3083tr_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tr.values = true := by
  decide +kernel
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3083tl c3083tr (by decide +kernel) c3083tl_closed c3083tr_closed
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 1208700677
noncomputable def c3084tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3310ffc0303c030c43cf0000c03f300c3c033f0
noncomputable def c3084tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03303f34f0323c3f803cd003c40f0d0333433cd
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3084t⟩
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 2) c3084tl.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 2) c3084tr.values = true := by
  decide +kernel
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 2) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 1208732677
noncomputable def c3085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc323ff7ffdf0fbcfd03c4cfd33f003030f3c3cf3f03fd
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3085t⟩
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  decide +kernel
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 1208740677
noncomputable def c3086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfefff43fd3ff7c3233f40f1f0f4c3c00c3c30f0c7cfd
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3086t⟩
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  decide +kernel
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 1208748677
noncomputable def c3087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3233fbcfe0ff4ffd00c0c3c03c7ffd
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3087t⟩
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087t.values = true := by
  decide +kernel
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 1208772677
noncomputable def c3088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f03fc00c03f030f0ffc
noncomputable def c3088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfe3ffbffef0cbc3e0ff4ffdfff4cfe
noncomputable def c3088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3088tl c3088tr
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3088t⟩
theorem c3088tl_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tl.values = true := by
  decide +kernel
theorem c3088tr_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tr.values = true := by
  decide +kernel
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3088tl c3088tr (by decide +kernel) c3088tl_closed c3088tr_closed
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 1208780677
noncomputable def c3089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f43f133f4ffc00c0c3c33f00f1
noncomputable def c3089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfefffbc3e3ff7ffdf0c8cfe
noncomputable def c3089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3089tl c3089tr
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3089t⟩
theorem c3089tl_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tl.values = true := by
  decide +kernel
theorem c3089tr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tr.values = true := by
  decide +kernel
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3089tl c3089tr (by decide +kernel) c3089tl_closed c3089tr_closed
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 1208788677
noncomputable def c3090t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffbf0333cff8f0323c3f80ffe0cff400f103fc433fc000c0303c0fff03ffd
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3090t⟩
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 2) c3090t.values = true := by
  decide +kernel
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 15291844677
noncomputable def c3091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1f0cbcfc00c0c3cf0f3ffc
noncomputable def c3091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c3091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3091tl c3091tr
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3091t⟩
theorem c3091tl_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tl.values = true := by
  decide +kernel
theorem c3091tr_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tr.values = true := by
  decide +kernel
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3091tl c3091tr (by decide +kernel) c3091tl_closed c3091tr_closed
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 8895044677
noncomputable def c3092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff233cbc32fccbcf2fcf033c3cf0c3c00c0330f0f00f1
noncomputable def c3092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccff03ff0f0f3ff33f3cfffef3f8ffef0cfff3
noncomputable def c3092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3092tl c3092tr
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3092t⟩
theorem c3092tl_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tl.values = true := by
  decide +kernel
theorem c3092tr_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tr.values = true := by
  decide +kernel
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3092tl c3092tr (by decide +kernel) c3092tl_closed c3092tr_closed
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 15295044677
noncomputable def c3093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff3fbc33f3ffc3e03c7c3233f003030f3c3cf3f0cfe
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3093t⟩
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  decide +kernel
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 21695044677
noncomputable def c3094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f133f03fc00c03f030f0ffc
noncomputable def c3094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffffbc3333fbcfe3ff8cff
noncomputable def c3094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3094tl c3094tr
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3094t⟩
theorem c3094tl_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tl.values = true := by
  decide +kernel
theorem c3094tr_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tr.values = true := by
  decide +kernel
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3094tl c3094tr (by decide +kernel) c3094tl_closed c3094tr_closed
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 3778276677
noncomputable def c3095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c80330f340cdc3373cd00340f1c3c4c3c00c0c3000c700d
noncomputable def c3095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf003cff3ffcc3f303cf0f3cfcc0cf
noncomputable def c3095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3095tl c3095tr
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3095t⟩
theorem c3095tl_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tl.values = true := by
  decide +kernel
theorem c3095tr_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tr.values = true := by
  decide +kernel
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3095tl c3095tr (by decide +kernel) c3095tl_closed c3095tr_closed
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 3778292677
noncomputable def c3096tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33c0ccf0303ccc0f0033cfc0c0f330000c330303c0c3f330
noncomputable def c3096tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc337c00df033430cd003c7c0f13ccf3f33cf00c7ccf1
noncomputable def c3096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c3096tll c3096tlr
noncomputable def c3096trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c830f2cc3c8f0f23f337fccdfc3343ccdcf334f032
noncomputable def c3096trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33cf30ffcc3cf0cffc0ccf00fcf3c8fcf2ff3cbf00f
noncomputable def c3096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c3096trl c3096trr
noncomputable def c3096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c3096tl c3096tr
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c3096t⟩
theorem c3096tll_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tll.values = true := by
  decide +kernel
theorem c3096tlr_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tlr.values = true := by
  decide +kernel
theorem c3096tl_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c3096tll c3096tlr (by decide +kernel) c3096tll_closed c3096tlr_closed
theorem c3096trl_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096trl.values = true := by
  decide +kernel
theorem c3096trr_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096trr.values = true := by
  decide +kernel
theorem c3096tr_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c3096trl c3096trr (by decide +kernel) c3096trl_closed c3096trr_closed
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c3096tl c3096tr (by decide +kernel) c3096tl_closed c3096tr_closed
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 3778388677
noncomputable def c3097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb03d03f70fdc0c40f100c0c3030f30f1
noncomputable def c3097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333cff2f3c83f2cfcbff2
noncomputable def c3097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3097tl c3097tr
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3097t⟩
theorem c3097tl_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tl.values = true := by
  decide +kernel
theorem c3097tr_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tr.values = true := by
  decide +kernel
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3097tl c3097tr (by decide +kernel) c3097tl_closed c3097tr_closed
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 8898244677
noncomputable def c3098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0cccf2f3cbc0f03c4f3cfcf3c3c00c0c3c0cf3c32
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3098t⟩
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  decide +kernel
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 10178260677
noncomputable def c3099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffc37c32f0cc30dcc340f100c0c3cc3c4f0d
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3099t⟩
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099t.values = true := by
  decide +kernel
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 10178292677
noncomputable def c3100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8f0df03430dfc34f3c03c4c3c00c003cf0f0c0d
noncomputable def c3100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33ff33f3cfff2fccbcf2f0cfff3
noncomputable def c3100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3100tl c3100tr
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3100t⟩
theorem c3100tl_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tl.values = true := by
  decide +kernel
theorem c3100tr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tr.values = true := by
  decide +kernel
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3100tl c3100tr (by decide +kernel) c3100tl_closed c3100tr_closed
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 10178340677
noncomputable def c3101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc323cf7f3df0cccf1f3c7c3c00c0c3c03c433d
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3101t⟩
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  decide +kernel
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 10178348677
noncomputable def c3102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff3cbc3233cbc333cf7c3d0cf40f100c0c3c30f7f3d
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3102t⟩
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  decide +kernel
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 11464644677
noncomputable def c3103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3bf0ef0cfc320c380f100c0c3cc3c730e
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3103t⟩
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  decide +kernel
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 11477444677
noncomputable def c3104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff2303bf32f0c8f32f3c8f3c03c4c3c00c003cf0f0c32
noncomputable def c3104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33ff33f3cff0e0c38f0ef0cfff3
noncomputable def c3104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3104tl c3104tr
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3104t⟩
theorem c3104tl_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tl.values = true := by
  decide +kernel
theorem c3104tr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tr.values = true := by
  decide +kernel
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3104tl c3104tr (by decide +kernel) c3104tl_closed c3104tr_closed
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 11496644677
noncomputable def c3105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff3e0cf8f3ef0cccf1f3c7c3c00c0c3c03c7c32
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3105t⟩
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  decide +kernel
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 11509444677
noncomputable def c3106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbcf2ffcbc3203c43f1fcc8ffc33f3cfc3cf003003c0c3c03f3ffc
noncomputable def c3106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fff3f03cccffccfffef0cff3e0cf8f3ef3fbcf3
noncomputable def c3106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3106tl c3106tr
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3106t⟩
theorem c3106tl_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tl.values = true := by
  decide +kernel
theorem c3106tr_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tr.values = true := by
  decide +kernel
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3106tl c3106tr (by decide +kernel) c3106tl_closed c3106tr_closed
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 16578276677
noncomputable def c3107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd30c40f100c3c3030f30f1
noncomputable def c3107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc0fccfff0cccf3f3cfcff
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3107t⟩
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tl.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tr.values = true := by
  decide +kernel
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 16578316677
noncomputable def c3108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334cf1f3c7c0df0f3c3100c3c3030f00f1
noncomputable def c3108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3cfff3f33ffc3ff0cbc3330fc33f
noncomputable def c3108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3108tl c3108tr
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3108t⟩
theorem c3108tl_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tl.values = true := by
  decide +kernel
theorem c3108tr_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tr.values = true := by
  decide +kernel
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3108tl c3108tr (by decide +kernel) c3108tl_closed c3108tr_closed
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 21701444677
noncomputable def c3109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fccce30cbc32f3380f13ff3ffc0ff0030c0f0c3ccff30f1
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3109t⟩
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  decide +kernel
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 21707844677
noncomputable def c3110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1c3fc400f13cff3f3fcc03c4303c0cff303f0000c003f0f0fc333fc
noncomputable def c3110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fc00ff0c0cff033c03ffc00e3c33b00323ffc7fff13c0cbf0ce
noncomputable def c3110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c3110tl c3110tr
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3110t⟩
theorem c3110tl_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tl.values = true := by
  decide +kernel
theorem c3110tr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tr.values = true := by
  decide +kernel
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c3110tl c3110tr (by decide +kernel) c3110tl_closed c3110tr_closed
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 21717444677
noncomputable def c3111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0cf0f3c00c0c3cf0f3f3c
noncomputable def c3111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccfff038ccef0c8cf2f3cbcce
noncomputable def c3111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3111tl c3111tr
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3111t⟩
theorem c3111tl_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tl.values = true := by
  decide +kernel
theorem c3111tr_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tr.values = true := by
  decide +kernel
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3111tl c3111tr (by decide +kernel) c3111tl_closed c3111tr_closed
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 21723844677
noncomputable def c3112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff0f3c00c03f030f0cfc
noncomputable def c3112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0effc800e303bf320fc4032f0cbcf2
noncomputable def c3112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3112tll c3112tlr
noncomputable def c3112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ff38c33f0cfcce3c3bf0e3338fce
noncomputable def c3112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffff3ff3cfff3f0fc0ff
noncomputable def c3112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3112trl c3112trr
noncomputable def c3112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3112tl c3112tr
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3112t⟩
theorem c3112tll_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tll.values = true := by
  decide +kernel
theorem c3112tlr_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tlr.values = true := by
  decide +kernel
theorem c3112tl_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3112tll c3112tlr (by decide +kernel) c3112tll_closed c3112tlr_closed
theorem c3112trl_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112trl.values = true := by
  decide +kernel
theorem c3112trr_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112trr.values = true := by
  decide +kernel
theorem c3112tr_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3112trl c3112trr (by decide +kernel) c3112trl_closed c3112trr_closed
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3112tl c3112tr (by decide +kernel) c3112tl_closed c3112tr_closed
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 21727044677
noncomputable def c3113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff0f3c00c00f030f00fc
noncomputable def c3113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0effc8c0ef03bf3203c43f1f0cbcf2
noncomputable def c3113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3113tll c3113tlr
noncomputable def c3113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffccfcf3ffcffce333bcce3f3bc33
noncomputable def c3113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c3113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3113trl c3113trr
noncomputable def c3113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c3113tl c3113tr
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3113t⟩
theorem c3113tll_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tll.values = true := by
  decide +kernel
theorem c3113tlr_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tlr.values = true := by
  decide +kernel
theorem c3113tl_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3113tll c3113tlr (by decide +kernel) c3113tll_closed c3113tlr_closed
theorem c3113trl_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113trl.values = true := by
  decide +kernel
theorem c3113trr_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113trr.values = true := by
  decide +kernel
theorem c3113tr_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3113trl c3113trr (by decide +kernel) c3113trl_closed c3113trr_closed
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c3113tl c3113tr (by decide +kernel) c3113tl_closed c3113tr_closed
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 21733444677
noncomputable def c3114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfef0c8cfef0ccffcfff3c3c00c0c3c0ff00f1
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3114t⟩
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  decide +kernel
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 21739844677
noncomputable def c3115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfef0f8cfef0cfffc03c43fc00c0c3c3ff3c32
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3115t⟩
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  decide +kernel
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 21743044677
noncomputable def c3116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc0f13ff3ffcf3f003030f0cfc0ff3c32
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3116t⟩
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  decide +kernel
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 21749444677
noncomputable def c3117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33fbcfef0cfffc03c43fc00c0c3c3ff3c32
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3117t⟩
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  decide +kernel
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 21755844677
noncomputable def c3118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1f0c8ffc00c0c3c0ff3ffc
noncomputable def c3118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccfff3ffffef3f83fe3ffbc33
noncomputable def c3118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3118tl c3118tr
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3118t⟩
theorem c3118tl_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tl.values = true := by
  decide +kernel
theorem c3118tr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tr.values = true := by
  decide +kernel
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3118tl c3118tr (by decide +kernel) c3118tl_closed c3118tr_closed
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 21759044677
noncomputable def c3119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f133f03fc00c03f030f0ffc
noncomputable def c3119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffffbc3333fbcfe3ff8cff
noncomputable def c3119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3119tl c3119tr
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3119t⟩
theorem c3119tl_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tl.values = true := by
  decide +kernel
theorem c3119tr_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tr.values = true := by
  decide +kernel
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3119tl c3119tr (by decide +kernel) c3119tl_closed c3119tr_closed
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 22978260677
noncomputable def c3120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1003403100c0c3030f00f1
noncomputable def c3120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fffcd0f373cd3f37c32
noncomputable def c3120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3120tl c3120tr
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3120t⟩
theorem c3120tl_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tl.values = true := by
  decide +kernel
theorem c3120tr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tr.values = true := by
  decide +kernel
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3120tl c3120tr (by decide +kernel) c3120tl_closed c3120tr_closed
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 22978292677
noncomputable def c3121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cbf323f37ccd0f37fcd03c4f3cfcf0c3c00c03300cf0ccd
noncomputable def c3121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff33f3cfff2f3c8ff2f0cfff3
noncomputable def c3121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3121tl c3121tr
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3121t⟩
theorem c3121tl_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tl.values = true := by
  decide +kernel
theorem c3121tr_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tr.values = true := by
  decide +kernel
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3121tl c3121tr (by decide +kernel) c3121tl_closed c3121tr_closed
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 22978300677
noncomputable def c3122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c4cf000c0c303cc0ff0
noncomputable def c3122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337f0d033430d0034c0df034f0d
noncomputable def c3122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3122tll c3122tlr
noncomputable def c3122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcf2ffcbc320f34fcdff37f32
noncomputable def c3122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff3cfff3f0fccff
noncomputable def c3122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3122trl c3122trr
noncomputable def c3122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3122tl c3122tr
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3122t⟩
theorem c3122tll_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tll.values = true := by
  decide +kernel
theorem c3122tlr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tlr.values = true := by
  decide +kernel
theorem c3122tl_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3122tll c3122tlr (by decide +kernel) c3122tll_closed c3122tlr_closed
theorem c3122trl_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122trl.values = true := by
  decide +kernel
theorem c3122trr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122trr.values = true := by
  decide +kernel
theorem c3122tr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3122trl c3122trr (by decide +kernel) c3122trl_closed c3122trr_closed
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3122tl c3122tr (by decide +kernel) c3122tl_closed c3122tr_closed
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 22978316677
noncomputable def c3123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff2f0c8fcdff37f32f3340cd3334f3c00c0c3c03c43cd
noncomputable def c3123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcfff0fc3f3ffcc0f30ccff33f3cc33f
noncomputable def c3123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3123tl c3123tr
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3123t⟩
theorem c3123tl_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tl.values = true := by
  decide +kernel
theorem c3123tr_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tr.values = true := by
  decide +kernel
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3123tl c3123tr (by decide +kernel) c3123tl_closed c3123tr_closed
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 22978340677
noncomputable def c3124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfffff43fd3ff7c3233f40f1f0f4c3c00c3c30f0c7cfd
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3124t⟩
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  decide +kernel
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 22978356677
noncomputable def c3125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc32f0cccff0ff4ffd00c0c3c03c7ffd
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3125t⟩
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125t.values = true := by
  decide +kernel
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 24277444677
noncomputable def c3126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8ccef3cbf3233c8ff203c4f3cfcf0c3c00c03300cf3c32
noncomputable def c3126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fff33f3cffce0f38fcef0cfff3
noncomputable def c3126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c3126tl c3126tr
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3126t⟩
theorem c3126tl_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126tl.values = true := by
  decide +kernel
theorem c3126tr_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126tr.values = true := by
  decide +kernel
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c3126tl c3126tr (by decide +kernel) c3126tl_closed c3126tr_closed
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 24309444677
noncomputable def c3127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c03f030f03fc
noncomputable def c3127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffffbc3333fc3fef0f8cfef3f8ffe
noncomputable def c3127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3127tl c3127tr
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3127t⟩
theorem c3127tl_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tl.values = true := by
  decide +kernel
theorem c3127tr_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tr.values = true := by
  decide +kernel
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3127tl c3127tr (by decide +kernel) c3127tl_closed c3127tr_closed
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 3848996677
noncomputable def c3128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfcc0c40f1c3c0c3c00c0c3003c0cfc
noncomputable def c3128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00cbc32f0380cdcfc4ff1ffc70cd
noncomputable def c3128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3128tl c3128tr
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3128t⟩
theorem c3128tl_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tl.values = true := by
  decide +kernel
theorem c3128tr_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tr.values = true := by
  decide +kernel
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3128tl c3128tr (by decide +kernel) c3128tl_closed c3128tr_closed
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 10248996677
noncomputable def c3129tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xeb70000e45400000032812b70000e454adc0000281047155563d311c55558f4eb700000a040568155de08e3a002af5238e801f6dc0001555625000000001806e0a0000600002800048c000a001da931d68155de0
noncomputable def c3129tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc75c05555bdb89000050f015c05555be388aaaac56eb70002ab28008aaaac56c75a00031fa38eaaaaabac76e0003ea8002aaaaaba01520000e0b11c0155ea9000aaaedcd638eaabb735015a0003078adc000aaca
noncomputable def c3129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76237069993) c3129tl c3129tr
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2aaaaa80050000), (unpackWindows 11 3 5 0x11c7711c0238eb7056e23888011c75a02b40028000), c3129t⟩
theorem c3129tl_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129tl.values = true := by
  decide +kernel
theorem c3129tr_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129tr.values = true := by
  decide +kernel
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76237069993) c3129tl c3129tr (by decide +kernel) c3129tl_closed c3129tr_closed
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 20488996677
noncomputable def c3130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcc0c70f000c0c3003c0c3c
noncomputable def c3130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc337c32f03bff10fc73f13fc40cd
noncomputable def c3130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3130tl c3130tr
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3130t⟩
theorem c3130tl_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tl.values = true := by
  decide +kernel
theorem c3130tr_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tr.values = true := by
  decide +kernel
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3130tl c3130tr (by decide +kernel) c3130tl_closed c3130tr_closed
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
