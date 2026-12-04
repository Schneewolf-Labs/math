import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c3285M : Machine 4 := unpackMachine4 456199457
noncomputable def c3285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc037c0dc3c7c3103c400dc0c7cfc00c7c3c00c0c3c33f0c31
noncomputable def c3285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00ccce033b0cef33b3f23fcbcf2c3c8cf20fcbff2
noncomputable def c3285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3285tl c3285tr
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3285t⟩
theorem c3285tl_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tl.values = true := by
  decide +kernel
theorem c3285tr_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tr.values = true := by
  decide +kernel
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3285tl c3285tr (by decide +kernel) c3285tl_closed c3285tr_closed
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 468999457
noncomputable def c3286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f13c0c4ff31003c430fc000c00f3000cf03cfc
noncomputable def c3286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c30f33803cef000c03f20f3c4f00d3fc3430ce
noncomputable def c3286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c3286tl c3286tr
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3286t⟩
theorem c3286tl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tl.values = true := by
  decide +kernel
theorem c3286tr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tr.values = true := by
  decide +kernel
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c3286tl c3286tr (by decide +kernel) c3286tl_closed c3286tr_closed
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 472199457
noncomputable def c3287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f13ffc40f31003c4f0f10c3f0f031000c0333c0fcf00331
noncomputable def c3287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c303f0c3fcef000c00c300fc830ce00c340f0d033c833ce
noncomputable def c3287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c3287tl c3287tr
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c3287t⟩
theorem c3287tl_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tl.values = true := by
  decide +kernel
theorem c3287tr_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tr.values = true := by
  decide +kernel
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c3287tl c3287tr (by decide +kernel) c3287tl_closed c3287tr_closed
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 484999457
noncomputable def c3288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec00c0fef0343f233f8c31f0c7c3c00c0c3c33f00f1
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3288t⟩
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288t.values = true := by
  decide +kernel
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 488199457
noncomputable def c3289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb0030fc80fe33f80f13034c3100c0cfcf0c7c0d
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3289t⟩
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289t.values = true := by
  decide +kernel
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 1793799457
noncomputable def c3290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f1f037cfc00c3c3033f00f1
noncomputable def c3290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2c00f3f230cbc320fc8ff2
noncomputable def c3290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3290tl c3290tr
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3290t⟩
theorem c3290tl_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290tl.values = true := by
  decide +kernel
theorem c3290tr_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290tr.values = true := by
  decide +kernel
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3290tl c3290tr (by decide +kernel) c3290tl_closed c3290tr_closed
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 4353799457
noncomputable def c3291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2c00c00f0fcb3f200c8c32f0c8ff2
noncomputable def c3291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3291tl c3291tr
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3291t⟩
theorem c3291tl_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291tl.values = true := by
  decide +kernel
theorem c3291tr_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291tr.values = true := by
  decide +kernel
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3291tl c3291tr (by decide +kernel) c3291tl_closed c3291tr_closed
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 5633799457
noncomputable def c3292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf0340cdc337cfc03c7c3000c0c3033f30f1
noncomputable def c3292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fff2000f0030fcb3f2c0c8c32f0c8ff2
noncomputable def c3292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3292tl c3292tr
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3292t⟩
theorem c3292tl_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292tl.values = true := by
  decide +kernel
theorem c3292tr_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292tr.values = true := by
  decide +kernel
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3292tl c3292tr (by decide +kernel) c3292tl_closed c3292tr_closed
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 8193799457
noncomputable def c3293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc00c00ff0cbccd30c83f203340f1f037c3000c0c3033f0ccd
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3293t⟩
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293t.values = true := by
  decide +kernel
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 10753799457
noncomputable def c3294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00f30cbc320fcbc0d3334cfc00c3c3003c7ccd
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3294t⟩
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294t.values = true := by
  decide +kernel
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 14593799457
noncomputable def c3295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffff2c00c03f0fcb3f2f334c32f0c8ff2
noncomputable def c3295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3295tl c3295tr
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3295t⟩
theorem c3295tl_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tl.values = true := by
  decide +kernel
theorem c3295tr_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tr.values = true := by
  decide +kernel
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3295tl c3295tr (by decide +kernel) c3295tl_closed c3295tr_closed
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 17153799457
noncomputable def c3296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f1f037cfc00c3c3033f00f1
noncomputable def c3296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2c00f3f230cbc320fc8ff2
noncomputable def c3296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3296tl c3296tr
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3296t⟩
theorem c3296tl_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296tl.values = true := by
  decide +kernel
theorem c3296tr_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296tr.values = true := by
  decide +kernel
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3296tl c3296tr (by decide +kernel) c3296tl_closed c3296tr_closed
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 20993799457
noncomputable def c3297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d33340f133f0ffc0fc43f03fc0cf000c3c30f3c3ff0
noncomputable def c3297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3ffc320fcbfcd0f34fcd30cb003
noncomputable def c3297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3297tl c3297tr
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3297t⟩
theorem c3297tl_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297tl.values = true := by
  decide +kernel
theorem c3297tr_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297tr.values = true := by
  decide +kernel
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3297tl c3297tr (by decide +kernel) c3297tl_closed c3297tr_closed
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
noncomputable def c3298M : Machine 4 := unpackMachine4 4417799457
noncomputable def c3298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc0d03370cdf3f00f100c0c3033f30f1
noncomputable def c3298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0fc00cc03cfc8ff2ffcbc03
noncomputable def c3298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3298tl c3298tr
noncomputable def c3298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3298t⟩
theorem c3298tl_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298tl.values = true := by
  decide +kernel
theorem c3298tr_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298tr.values = true := by
  decide +kernel
theorem c3298t_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3298tl c3298tr (by decide +kernel) c3298tl_closed c3298tr_closed
noncomputable def c3298 : VerifiedNonhalting4 := ⟨c3298M,
  GhostNGram.check_neverHalts c3298M c3298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3298t_closed)⟩
noncomputable def c3299M : Machine 4 := unpackMachine4 5697799457
noncomputable def c3299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300fc03003c3f2000c0f100c0cfcf037003
noncomputable def c3299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3299t⟩
theorem c3299t_closed : every (GhostNGram.checkLocal c3299M c3299S 1) c3299t.values = true := by
  decide +kernel
noncomputable def c3299 : VerifiedNonhalting4 := ⟨c3299M,
  GhostNGram.check_neverHalts c3299M c3299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3299t_closed)⟩
noncomputable def c3300M : Machine 4 := unpackMachine4 9537799457
noncomputable def c3300t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c0003f000cf00300034f00d000c030fc003c403f2
noncomputable def c3300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c3300t⟩
theorem c3300t_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300t.values = true := by
  decide +kernel
noncomputable def c3300 : VerifiedNonhalting4 := ⟨c3300M,
  GhostNGram.check_neverHalts c3300M c3300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3300t_closed)⟩
noncomputable def c3301M : Machine 4 := unpackMachine4 12097799457
noncomputable def c3301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f300fc03003c3f2000c0f100c0cfcf037003
noncomputable def c3301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3301t⟩
theorem c3301t_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301t.values = true := by
  decide +kernel
noncomputable def c3301 : VerifiedNonhalting4 := ⟨c3301M,
  GhostNGram.check_neverHalts c3301M c3301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3301t_closed)⟩
noncomputable def c3302M : Machine 4 := unpackMachine4 14657799457
noncomputable def c3302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0300ff03fffcb0030fcb3f23fc8c03
noncomputable def c3302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3302tl c3302tr
noncomputable def c3302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3302t⟩
theorem c3302tl_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tl.values = true := by
  decide +kernel
theorem c3302tr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tr.values = true := by
  decide +kernel
theorem c3302t_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3302tl c3302tr (by decide +kernel) c3302tl_closed c3302tr_closed
noncomputable def c3302 : VerifiedNonhalting4 := ⟨c3302M,
  GhostNGram.check_neverHalts c3302M c3302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3302t_closed)⟩
noncomputable def c3303M : Machine 4 := unpackMachine4 17217799457
noncomputable def c3303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbc0d3337ccdf3f00f100c3c3033f30f1
noncomputable def c3303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3fc00cc03cfc8ff2ffcbc03
noncomputable def c3303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3303tl c3303tr
noncomputable def c3303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3303t⟩
theorem c3303tl_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tl.values = true := by
  decide +kernel
theorem c3303tr_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tr.values = true := by
  decide +kernel
theorem c3303t_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3303tl c3303tr (by decide +kernel) c3303tl_closed c3303tr_closed
noncomputable def c3303 : VerifiedNonhalting4 := ⟨c3303M,
  GhostNGram.check_neverHalts c3303M c3303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3303t_closed)⟩
noncomputable def c3304M : Machine 4 := unpackMachine4 18497799457
noncomputable def c3304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc03f00c03ff0343f200c0cfc03c7003
noncomputable def c3304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3304t⟩
theorem c3304t_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304t.values = true := by
  decide +kernel
noncomputable def c3304 : VerifiedNonhalting4 := ⟨c3304M,
  GhostNGram.check_neverHalts c3304M c3304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3304t_closed)⟩
noncomputable def c3305M : Machine 4 := unpackMachine4 21057799457
noncomputable def c3305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0d0fc4c0d3ff0cfcf3f00f1ffc03f03fc0cf000c00f0f3c00fc
noncomputable def c3305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3fff0ff03f30fc0fff00f003300ffcd0f34fcd0fc803f
noncomputable def c3305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3305tl c3305tr
noncomputable def c3305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3305t⟩
theorem c3305tl_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tl.values = true := by
  decide +kernel
theorem c3305tr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tr.values = true := by
  decide +kernel
theorem c3305t_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3305tl c3305tr (by decide +kernel) c3305tl_closed c3305tr_closed
noncomputable def c3305 : VerifiedNonhalting4 := ⟨c3305M,
  GhostNGram.check_neverHalts c3305M c3305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3305t_closed)⟩
noncomputable def c3306M : Machine 4 := unpackMachine4 22337799457
noncomputable def c3306t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ffc0033c00c003f3c03400cd000c030fc003c403f2
noncomputable def c3306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c3306t⟩
theorem c3306t_closed : every (GhostNGram.checkLocal c3306M c3306S 2) c3306t.values = true := by
  decide +kernel
noncomputable def c3306 : VerifiedNonhalting4 := ⟨c3306M,
  GhostNGram.check_neverHalts c3306M c3306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3306t_closed)⟩
noncomputable def c3307M : Machine 4 := unpackMachine4 24897799457
noncomputable def c3307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccdff343f203c7c0d00c0cfc3ff3f0d
noncomputable def c3307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3fc0c0c3c30f303300fc030c0cf03
noncomputable def c3307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c3307tll c3307tlr
noncomputable def c3307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcc3ff0fc33fff0c03f0f0f3c33f0f03f
noncomputable def c3307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfffcfc0ffc3ffcff
noncomputable def c3307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3903) c3307trl c3307trr
noncomputable def c3307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c3307tl c3307tr
noncomputable def c3307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3307t⟩
theorem c3307tll_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tll.values = true := by
  decide +kernel
theorem c3307tlr_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tlr.values = true := by
  decide +kernel
theorem c3307tl_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c3307tll c3307tlr (by decide +kernel) c3307tll_closed c3307tlr_closed
theorem c3307trl_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307trl.values = true := by
  decide +kernel
theorem c3307trr_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307trr.values = true := by
  decide +kernel
theorem c3307tr_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3903) c3307trl c3307trr (by decide +kernel) c3307trl_closed c3307trr_closed
theorem c3307t_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c3307tl c3307tr (by decide +kernel) c3307tl_closed c3307tr_closed
noncomputable def c3307 : VerifiedNonhalting4 := ⟨c3307M,
  GhostNGram.check_neverHalts c3307M c3307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3307t_closed)⟩
noncomputable def c3308M : Machine 4 := unpackMachine4 1985799457
noncomputable def c3308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffcb033cfcb0cd0fc8ff2f0340f1c3c4cfc00c0c30f3f00cd
noncomputable def c3308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3308t⟩
theorem c3308t_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308t.values = true := by
  decide +kernel
noncomputable def c3308 : VerifiedNonhalting4 := ⟨c3308M,
  GhostNGram.check_neverHalts c3308M c3308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3308t_closed)⟩
noncomputable def c3309M : Machine 4 := unpackMachine4 4545799457
noncomputable def c3309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fff2c0cf3f200c83f23fc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3309t⟩
theorem c3309t_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309t.values = true := by
  decide +kernel
noncomputable def c3309 : VerifiedNonhalting4 := ⟨c3309M,
  GhostNGram.check_neverHalts c3309M c3309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3309t_closed)⟩
noncomputable def c3310M : Machine 4 := unpackMachine4 5825799457
noncomputable def c3310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0ccff20fcb3f2ffc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3310t⟩
theorem c3310t_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310t.values = true := by
  decide +kernel
noncomputable def c3310 : VerifiedNonhalting4 := ⟨c3310M,
  GhostNGram.check_neverHalts c3310M c3310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3310t_closed)⟩
noncomputable def c3311M : Machine 4 := unpackMachine4 10945799457
noncomputable def c3311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1f037cfc00c0c3033f00f1
noncomputable def c3311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fff2c0cf3f200cb0320fc8ff2
noncomputable def c3311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3311tl c3311tr
noncomputable def c3311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3311t⟩
theorem c3311tl_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tl.values = true := by
  decide +kernel
theorem c3311tr_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tr.values = true := by
  decide +kernel
theorem c3311t_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3311tl c3311tr (by decide +kernel) c3311tl_closed c3311tr_closed
noncomputable def c3311 : VerifiedNonhalting4 := ⟨c3311M,
  GhostNGram.check_neverHalts c3311M c3311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3311t_closed)⟩
noncomputable def c3312M : Machine 4 := unpackMachine4 12225799457
noncomputable def c3312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0ccff20fcb3f2ffc80cdc3c7c0df3f003030c0cfc03c70cd
noncomputable def c3312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3312t⟩
theorem c3312t_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312t.values = true := by
  decide +kernel
noncomputable def c3312 : VerifiedNonhalting4 := ⟨c3312M,
  GhostNGram.check_neverHalts c3312M c3312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3312t_closed)⟩
noncomputable def c3313M : Machine 4 := unpackMachine4 14785799457
noncomputable def c3313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcb033cfcb0cd0fc8ff2f0340f1c3c4cfc00c0c30f3f00cd
noncomputable def c3313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3313t⟩
theorem c3313t_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313t.values = true := by
  decide +kernel
noncomputable def c3313 : VerifiedNonhalting4 := ⟨c3313M,
  GhostNGram.check_neverHalts c3313M c3313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3313t_closed)⟩
noncomputable def c3314M : Machine 4 := unpackMachine4 17345799457
noncomputable def c3314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffcb03300ff3f2f334c320fc8ff2
noncomputable def c3314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3314tl c3314tr
noncomputable def c3314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3314t⟩
theorem c3314tl_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314tl.values = true := by
  decide +kernel
theorem c3314tr_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314tr.values = true := by
  decide +kernel
theorem c3314t_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3314tl c3314tr (by decide +kernel) c3314tl_closed c3314tr_closed
noncomputable def c3314 : VerifiedNonhalting4 := ⟨c3314M,
  GhostNGram.check_neverHalts c3314M c3314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3314t_closed)⟩
noncomputable def c3315M : Machine 4 := unpackMachine4 18625799457
noncomputable def c3315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc0ccc3300fcff2f3343f2cfcbff2
noncomputable def c3315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3315tl c3315tr
noncomputable def c3315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3315t⟩
theorem c3315tl_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315tl.values = true := by
  decide +kernel
theorem c3315tr_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315tr.values = true := by
  decide +kernel
theorem c3315t_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3315tl c3315tr (by decide +kernel) c3315tl_closed c3315tr_closed
noncomputable def c3315 : VerifiedNonhalting4 := ⟨c3315M,
  GhostNGram.check_neverHalts c3315M c3315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3315t_closed)⟩
noncomputable def c3316M : Machine 4 := unpackMachine4 22465799457
noncomputable def c3316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcb033cfcb0cd0fc8ff2f0340f1c3c4cfc00c0c30f3f00cd
noncomputable def c3316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3316t⟩
theorem c3316t_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316t.values = true := by
  decide +kernel
noncomputable def c3316 : VerifiedNonhalting4 := ⟨c3316M,
  GhostNGram.check_neverHalts c3316M c3316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3316t_closed)⟩
noncomputable def c3317M : Machine 4 := unpackMachine4 772999457
noncomputable def c3317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033033b0ce3fc83f2cfcbff2c3c4c3103c4cfc00c003cf3f3c0d
noncomputable def c3317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3317t⟩
theorem c3317t_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317t.values = true := by
  decide +kernel
noncomputable def c3317 : VerifiedNonhalting4 := ⟨c3317M,
  GhostNGram.check_neverHalts c3317M c3317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3317t_closed)⟩
noncomputable def c3318M : Machine 4 := unpackMachine4 776199457
noncomputable def c3318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf0ce00cfff2cfc8ff2033bc0dc3c400d30c403033f3cfc03c43f2
noncomputable def c3318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3318t⟩
theorem c3318t_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318t.values = true := by
  decide +kernel
noncomputable def c3318 : VerifiedNonhalting4 := ⟨c3318M,
  GhostNGram.check_neverHalts c3318M c3318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3318t_closed)⟩
noncomputable def c3319M : Machine 4 := unpackMachine4 804999457
noncomputable def c3319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4cfc00c0c3cf0f3cfc
noncomputable def c3319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c3319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3319tl c3319tr
noncomputable def c3319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3319t⟩
theorem c3319tl_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319tl.values = true := by
  decide +kernel
theorem c3319tr_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319tr.values = true := by
  decide +kernel
theorem c3319t_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3319tl c3319tr (by decide +kernel) c3319tl_closed c3319tr_closed
noncomputable def c3319 : VerifiedNonhalting4 := ⟨c3319M,
  GhostNGram.check_neverHalts c3319M c3319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3319t_closed)⟩
noncomputable def c3320M : Machine 4 := unpackMachine4 808199457
noncomputable def c3320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303303fb0fe3fc83f2cfcbff230340f1c3c7cfc00c0cfc30c7c0d
noncomputable def c3320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3320t⟩
theorem c3320t_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320t.values = true := by
  decide +kernel
noncomputable def c3320 : VerifiedNonhalting4 := ⟨c3320M,
  GhostNGram.check_neverHalts c3320M c3320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3320t_closed)⟩
noncomputable def c3321M : Machine 4 := unpackMachine4 827399457
noncomputable def c3321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb033ffcb3f23fc80fef0340f1c3c7cfc00c0cfc30c43f2
noncomputable def c3321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3321t⟩
theorem c3321t_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321t.values = true := by
  decide +kernel
noncomputable def c3321 : VerifiedNonhalting4 := ⟨c3321M,
  GhostNGram.check_neverHalts c3321M c3321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3321t_closed)⟩
noncomputable def c3322M : Machine 4 := unpackMachine4 2113799457
noncomputable def c3322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2c0cf3f230c83f23fc8ccdc3c7c0df3f0030f0c0cfc03c7ccd
noncomputable def c3322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3322t⟩
theorem c3322t_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322t.values = true := by
  decide +kernel
noncomputable def c3322 : VerifiedNonhalting4 := ⟨c3322M,
  GhostNGram.check_neverHalts c3322M c3322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3322t_closed)⟩
noncomputable def c3323M : Machine 4 := unpackMachine4 4673799457
noncomputable def c3323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2c0cc00f0fcb3f2f33403230c8ff2
noncomputable def c3323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3323tl c3323tr
noncomputable def c3323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3323t⟩
theorem c3323tl_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tl.values = true := by
  decide +kernel
theorem c3323tr_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tr.values = true := by
  decide +kernel
theorem c3323t_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3323tl c3323tr (by decide +kernel) c3323tl_closed c3323tr_closed
noncomputable def c3323 : VerifiedNonhalting4 := ⟨c3323M,
  GhostNGram.check_neverHalts c3323M c3323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3323t_closed)⟩
noncomputable def c3324M : Machine 4 := unpackMachine4 5953799457
noncomputable def c3324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f1f037cfc00c3c3033f00f1
noncomputable def c3324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033c0ccff230c83f2cfcbff2
noncomputable def c3324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3324tl c3324tr
noncomputable def c3324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3324t⟩
theorem c3324tl_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tl.values = true := by
  decide +kernel
theorem c3324tr_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tr.values = true := by
  decide +kernel
theorem c3324t_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3324tl c3324tr (by decide +kernel) c3324tl_closed c3324tr_closed
noncomputable def c3324 : VerifiedNonhalting4 := ⟨c3324M,
  GhostNGram.check_neverHalts c3324M c3324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3324t_closed)⟩
noncomputable def c3325M : Machine 4 := unpackMachine4 11073799457
noncomputable def c3325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f1f037cfc00c3c3033f00f1
noncomputable def c3325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2c0cf3f230cbc320fc8ff2
noncomputable def c3325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3325tl c3325tr
noncomputable def c3325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3325t⟩
theorem c3325tl_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325tl.values = true := by
  decide +kernel
theorem c3325tr_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325tr.values = true := by
  decide +kernel
theorem c3325t_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3325tl c3325tr (by decide +kernel) c3325tl_closed c3325tr_closed
noncomputable def c3325 : VerifiedNonhalting4 := ⟨c3325M,
  GhostNGram.check_neverHalts c3325M c3325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3325t_closed)⟩
noncomputable def c3326M : Machine 4 := unpackMachine4 12353799457
noncomputable def c3326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c7c0d3337cfc00c3c3033f00f1
noncomputable def c3326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0ccc33f0ccff2f0c83f2cfcbff2
noncomputable def c3326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3326tl c3326tr
noncomputable def c3326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3326t⟩
theorem c3326tl_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tl.values = true := by
  decide +kernel
theorem c3326tr_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tr.values = true := by
  decide +kernel
theorem c3326t_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3326tl c3326tr (by decide +kernel) c3326tl_closed c3326tr_closed
noncomputable def c3326 : VerifiedNonhalting4 := ⟨c3326M,
  GhostNGram.check_neverHalts c3326M c3326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3326t_closed)⟩
noncomputable def c3327M : Machine 4 := unpackMachine4 14913799457
noncomputable def c3327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1f0340cd33f3cfc00c0c30f0c00f1
noncomputable def c3327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffcb03300ff3f2f334c320fc8ff2
noncomputable def c3327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3327tl c3327tr
noncomputable def c3327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3327t⟩
theorem c3327tl_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tl.values = true := by
  decide +kernel
theorem c3327tr_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tr.values = true := by
  decide +kernel
theorem c3327t_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3327tl c3327tr (by decide +kernel) c3327tl_closed c3327tr_closed
noncomputable def c3327 : VerifiedNonhalting4 := ⟨c3327M,
  GhostNGram.check_neverHalts c3327M c3327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3327t_closed)⟩
noncomputable def c3328M : Machine 4 := unpackMachine4 17473799457
noncomputable def c3328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff2c0cf3f230c83f23fc8ccdc3c7c0df3f0030f0c0cfc03c7ccd
noncomputable def c3328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3328t⟩
theorem c3328t_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328t.values = true := by
  decide +kernel
noncomputable def c3328 : VerifiedNonhalting4 := ⟨c3328M,
  GhostNGram.check_neverHalts c3328M c3328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3328t_closed)⟩
noncomputable def c3329M : Machine 4 := unpackMachine4 18753799457
noncomputable def c3329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c7c0d3337cfc00c3c3033f00f1
noncomputable def c3329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03330ccff2f0c83f2cfcbff2
noncomputable def c3329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3329tl c3329tr
noncomputable def c3329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3329t⟩
theorem c3329tl_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tl.values = true := by
  decide +kernel
theorem c3329tr_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tr.values = true := by
  decide +kernel
theorem c3329t_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3329tl c3329tr (by decide +kernel) c3329tl_closed c3329tr_closed
noncomputable def c3329 : VerifiedNonhalting4 := ⟨c3329M,
  GhostNGram.check_neverHalts c3329M c3329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3329t_closed)⟩
noncomputable def c3330M : Machine 4 := unpackMachine4 897799457
noncomputable def c3330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cfff2cfc8ff2c0cf0f1f037cfc00c0cfc03c43f2
noncomputable def c3330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3330t⟩
theorem c3330t_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330t.values = true := by
  decide +kernel
noncomputable def c3330 : VerifiedNonhalting4 := ⟨c3330M,
  GhostNGram.check_neverHalts c3330M c3330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3330t_closed)⟩
noncomputable def c3331M : Machine 4 := unpackMachine4 8705799457
noncomputable def c3331tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c3331tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337f0d03340f1ffc0cfc3ff3c0d
noncomputable def c3331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c3331tll c3331tlr
noncomputable def c3331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f30fc03c30f033f3f3cccf0f30fc83cd3f37fcdc0cc00f
noncomputable def c3331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3331tl c3331tr
noncomputable def c3331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3331t⟩
theorem c3331tll_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tll.values = true := by
  decide +kernel
theorem c3331tlr_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tlr.values = true := by
  decide +kernel
theorem c3331tl_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c3331tll c3331tlr (by decide +kernel) c3331tll_closed c3331tlr_closed
theorem c3331tr_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tr.values = true := by
  decide +kernel
theorem c3331t_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3331tl c3331tr (by decide +kernel) c3331tl_closed c3331tr_closed
noncomputable def c3331 : VerifiedNonhalting4 := ⟨c3331M,
  GhostNGram.check_neverHalts c3331M c3331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3331t_closed)⟩
noncomputable def c3332M : Machine 4 := unpackMachine4 11265799457
noncomputable def c3332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f033033ff320cc8f320fc8fcdf0343cd33f003033c3cf003c7fcd
noncomputable def c3332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3332t⟩
theorem c3332t_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332t.values = true := by
  decide +kernel
noncomputable def c3332 : VerifiedNonhalting4 := ⟨c3332M,
  GhostNGram.check_neverHalts c3332M c3332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3332t_closed)⟩
noncomputable def c3333M : Machine 4 := unpackMachine4 12545799457
noncomputable def c3333tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcffc00fc33f3cf000c00f033c0ff0
noncomputable def c3333tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf37f0df337c0d03c43f13034f0d
noncomputable def c3333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3333tll c3333tlr
noncomputable def c3333trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccccc33ff343f2c0cfc33
noncomputable def c3333trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30fc3cf3f3c03c0cf
noncomputable def c3333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3333trl c3333trr
noncomputable def c3333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3333tl c3333tr
noncomputable def c3333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3333t⟩
theorem c3333tll_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tll.values = true := by
  decide +kernel
theorem c3333tlr_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tlr.values = true := by
  decide +kernel
theorem c3333tl_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3333tll c3333tlr (by decide +kernel) c3333tll_closed c3333tlr_closed
theorem c3333trl_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333trl.values = true := by
  decide +kernel
theorem c3333trr_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333trr.values = true := by
  decide +kernel
theorem c3333tr_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3333trl c3333trr (by decide +kernel) c3333trl_closed c3333trr_closed
theorem c3333t_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3333tl c3333tr (by decide +kernel) c3333tl_closed c3333tr_closed
noncomputable def c3333 : VerifiedNonhalting4 := ⟨c3333M,
  GhostNGram.check_neverHalts c3333M c3333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3333t_closed)⟩
noncomputable def c3334M : Machine 4 := unpackMachine4 16385799457
noncomputable def c3334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370f13037c0d33f3cfc00c0cf0f3c00f1
noncomputable def c3334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffffcb03303ff3f23f37fcd0fc8ff2
noncomputable def c3334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3334tl c3334tr
noncomputable def c3334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3334t⟩
theorem c3334tl_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334tl.values = true := by
  decide +kernel
theorem c3334tr_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334tr.values = true := by
  decide +kernel
theorem c3334t_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3334tl c3334tr (by decide +kernel) c3334tl_closed c3334tr_closed
noncomputable def c3334 : VerifiedNonhalting4 := ⟨c3334M,
  GhostNGram.check_neverHalts c3334M c3334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3334t_closed)⟩
noncomputable def c3335M : Machine 4 := unpackMachine4 18945799457
noncomputable def c3335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370f1f0343cd33f3cfc00c0cf0f3c00f1
noncomputable def c3335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff3fcbff2ff343f2cfcb033
noncomputable def c3335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3335tl c3335tr
noncomputable def c3335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3335t⟩
theorem c3335tl_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335tl.values = true := by
  decide +kernel
theorem c3335tr_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335tr.values = true := by
  decide +kernel
theorem c3335t_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3335tl c3335tr (by decide +kernel) c3335tl_closed c3335tr_closed
noncomputable def c3335 : VerifiedNonhalting4 := ⟨c3335M,
  GhostNGram.check_neverHalts c3335M c3335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3335t_closed)⟩
noncomputable def c3336M : Machine 4 := unpackMachine4 21505799457
noncomputable def c3336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f034cfc3ff00f10fc0ff000c0cf0f3c3ff0
noncomputable def c3336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fcb0330f34fcdff3703f
noncomputable def c3336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3336tl c3336tr
noncomputable def c3336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3336t⟩
theorem c3336tl_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336tl.values = true := by
  decide +kernel
theorem c3336tr_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336tr.values = true := by
  decide +kernel
theorem c3336t_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3336tl c3336tr (by decide +kernel) c3336tl_closed c3336tr_closed
noncomputable def c3336 : VerifiedNonhalting4 := ⟨c3336M,
  GhostNGram.check_neverHalts c3336M c3336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3336t_closed)⟩
noncomputable def c3337M : Machine 4 := unpackMachine4 24065799457
noncomputable def c3337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fcff2ff343f2ffc83cd03c7c0d33f003033c3cf0f3f0fcd
noncomputable def c3337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3337t⟩
theorem c3337t_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337t.values = true := by
  decide +kernel
noncomputable def c3337 : VerifiedNonhalting4 := ⟨c3337M,
  GhostNGram.check_neverHalts c3337M c3337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3337t_closed)⟩
noncomputable def c3338M : Machine 4 := unpackMachine4 25345799457
noncomputable def c3338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343cdf0340f10fc4ccd3ff0cfc0ff3cf000c0cf00fc3ffc
noncomputable def c3338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffffcf03fc3ffcf30fcf033ff343f233ccff3
noncomputable def c3338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3338tl c3338tr
noncomputable def c3338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3338t⟩
theorem c3338tl_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338tl.values = true := by
  decide +kernel
theorem c3338tr_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338tr.values = true := by
  decide +kernel
theorem c3338t_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3338tl c3338tr (by decide +kernel) c3338tl_closed c3338tr_closed
noncomputable def c3338 : VerifiedNonhalting4 := ⟨c3338M,
  GhostNGram.check_neverHalts c3338M c3338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3338t_closed)⟩
noncomputable def c3339M : Machine 4 := unpackMachine4 1092999457
noncomputable def c3339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30370f133c7cf133f3cfc00c00fcc3f00f1
noncomputable def c3339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf38fceff3bff20fcb3f23fc83ce
noncomputable def c3339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3339tl c3339tr
noncomputable def c3339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3339t⟩
theorem c3339tl_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339tl.values = true := by
  decide +kernel
theorem c3339tr_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339tr.values = true := by
  decide +kernel
theorem c3339t_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3339tl c3339tr (by decide +kernel) c3339tl_closed c3339tr_closed
noncomputable def c3339 : VerifiedNonhalting4 := ⟨c3339M,
  GhostNGram.check_neverHalts c3339M c3339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3339t_closed)⟩
noncomputable def c3340M : Machine 4 := unpackMachine4 1108999457
noncomputable def c3340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc4f0f1033c433f10c3f03cfc000c00f3003cf000f1
noncomputable def c3340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff30ff3bc033f0fcc33ce3c034ff0d00fc80fce
noncomputable def c3340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c3340tl c3340tr
noncomputable def c3340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3340t⟩
theorem c3340tl_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340tl.values = true := by
  decide +kernel
theorem c3340tr_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340tr.values = true := by
  decide +kernel
theorem c3340t_closed : every (GhostNGram.checkLocal c3340M c3340S 2) c3340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c3340tl c3340tr (by decide +kernel) c3340tl_closed c3340tr_closed
noncomputable def c3340 : VerifiedNonhalting4 := ⟨c3340M,
  GhostNGram.check_neverHalts c3340M c3340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3340t_closed)⟩
noncomputable def c3341M : Machine 4 := unpackMachine4 1124999457
noncomputable def c3341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb0330fc83fe3ff8cf1f3c7cfc00c0cfc03c7c0d
noncomputable def c3341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3341t⟩
theorem c3341t_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341t.values = true := by
  decide +kernel
noncomputable def c3341 : VerifiedNonhalting4 := ⟨c3341M,
  GhostNGram.check_neverHalts c3341M c3341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3341t_closed)⟩
noncomputable def c3342M : Machine 4 := unpackMachine4 1156999457
noncomputable def c3342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1f034c31f0c40f1f0f0cfc00c003cc0f3cfc
noncomputable def c3342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf0ce333bcce3fcbff2f3c83f2cfc80ce
noncomputable def c3342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3342tl c3342tr
noncomputable def c3342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3342t⟩
theorem c3342tl_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tl.values = true := by
  decide +kernel
theorem c3342tr_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tr.values = true := by
  decide +kernel
theorem c3342t_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3342tl c3342tr (by decide +kernel) c3342tl_closed c3342tr_closed
noncomputable def c3342 : VerifiedNonhalting4 := ⟨c3342M,
  GhostNGram.check_neverHalts c3342M c3342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3342t_closed)⟩
noncomputable def c3343M : Machine 4 := unpackMachine4 1160199457
noncomputable def c3343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d03c80f1c3c700d33f3cfc00c0c3cf0f3c31
noncomputable def c3343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccccef338033cfc8ff233cbcf20fcbff2
noncomputable def c3343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3343tl c3343tr
noncomputable def c3343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3343t⟩
theorem c3343tl_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tl.values = true := by
  decide +kernel
theorem c3343tr_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tr.values = true := by
  decide +kernel
theorem c3343t_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3343tl c3343tr (by decide +kernel) c3343tl_closed c3343tr_closed
noncomputable def c3343 : VerifiedNonhalting4 := ⟨c3343M,
  GhostNGram.check_neverHalts c3343M c3343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3343t_closed)⟩
noncomputable def c3344M : Machine 4 := unpackMachine4 1176199457
noncomputable def c3344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0df3f3c3100c3c3c33f00f1
noncomputable def c3344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f33b03303cfff2f3c83f23fc8cce
noncomputable def c3344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3344tl c3344tr
noncomputable def c3344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3344t⟩
theorem c3344tl_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344tl.values = true := by
  decide +kernel
theorem c3344tr_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344tr.values = true := by
  decide +kernel
theorem c3344t_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3344tl c3344tr (by decide +kernel) c3344tl_closed c3344tr_closed
noncomputable def c3344 : VerifiedNonhalting4 := ⟨c3344M,
  GhostNGram.check_neverHalts c3344M c3344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3344t_closed)⟩
noncomputable def c3345M : Machine 4 := unpackMachine4 1188999457
noncomputable def c3345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb033f3c83f233f80f1f034cfc00c3c3cf0c4cf2
noncomputable def c3345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3345t⟩
theorem c3345t_closed : every (GhostNGram.checkLocal c3345M c3345S 1) c3345t.values = true := by
  decide +kernel
noncomputable def c3345 : VerifiedNonhalting4 := ⟨c3345M,
  GhostNGram.check_neverHalts c3345M c3345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3345t_closed)⟩
noncomputable def c3346M : Machine 4 := unpackMachine4 1192199457
noncomputable def c3346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb033f3c83f233f80f1f034cfc00c3c3cf0c4cf2
noncomputable def c3346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3346t⟩
theorem c3346t_closed : every (GhostNGram.checkLocal c3346M c3346S 1) c3346t.values = true := by
  decide +kernel
noncomputable def c3346 : VerifiedNonhalting4 := ⟨c3346M,
  GhostNGram.check_neverHalts c3346M c3346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3346t_closed)⟩
noncomputable def c3347M : Machine 4 := unpackMachine4 2497799457
noncomputable def c3347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f13037c0d33f3cfc00c00fcc3f00f1
noncomputable def c3347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf33fcbff2c0cfcf3
noncomputable def c3347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3347tl c3347tr
noncomputable def c3347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3347t⟩
theorem c3347tl_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347tl.values = true := by
  decide +kernel
theorem c3347tr_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347tr.values = true := by
  decide +kernel
theorem c3347t_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3347tl c3347tr (by decide +kernel) c3347tl_closed c3347tr_closed
noncomputable def c3347 : VerifiedNonhalting4 := ⟨c3347M,
  GhostNGram.check_neverHalts c3347M c3347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3347t_closed)⟩
noncomputable def c3348M : Machine 4 := unpackMachine4 6337799457
noncomputable def c3348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfff200cf3f2ff343f23fcbc0d03c70f13ff003033f3cfcfff3ccd
noncomputable def c3348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00f033c3cfffcf3f33fcfcf3c3cccf30fcc00f
noncomputable def c3348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3348tl c3348tr
noncomputable def c3348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3348t⟩
theorem c3348tl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tl.values = true := by
  decide +kernel
theorem c3348tr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tr.values = true := by
  decide +kernel
theorem c3348t_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3348tl c3348tr (by decide +kernel) c3348tl_closed c3348tr_closed
noncomputable def c3348 : VerifiedNonhalting4 := ⟨c3348M,
  GhostNGram.check_neverHalts c3348M c3348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3348t_closed)⟩
noncomputable def c3349M : Machine 4 := unpackMachine4 10177799457
noncomputable def c3349t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cf3fc0333c3cc03f33c0340f0d000c030fc003c403f2
noncomputable def c3349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3349t⟩
theorem c3349t_closed : every (GhostNGram.checkLocal c3349M c3349S 2) c3349t.values = true := by
  decide +kernel
noncomputable def c3349 : VerifiedNonhalting4 := ⟨c3349M,
  GhostNGram.check_neverHalts c3349M c3349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3349t_closed)⟩
noncomputable def c3350M : Machine 4 := unpackMachine4 12737799457
noncomputable def c3350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccdff343f203c7c0d00c0cfc3ff3f0d
noncomputable def c3350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3fccc0f3c3cf33330cfc330cccf33
noncomputable def c3350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3350tll c3350tlr
noncomputable def c3350trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc0ff03c30fffcc00f0fcf3f33fcf00f
noncomputable def c3350trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccffc3c0cfc33fccf
noncomputable def c3350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3855) c3350trl c3350trr
noncomputable def c3350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3350tl c3350tr
noncomputable def c3350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3350t⟩
theorem c3350tll_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tll.values = true := by
  decide +kernel
theorem c3350tlr_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tlr.values = true := by
  decide +kernel
theorem c3350tl_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3350tll c3350tlr (by decide +kernel) c3350tll_closed c3350tlr_closed
theorem c3350trl_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350trl.values = true := by
  decide +kernel
theorem c3350trr_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350trr.values = true := by
  decide +kernel
theorem c3350tr_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3855) c3350trl c3350trr (by decide +kernel) c3350trl_closed c3350trr_closed
theorem c3350t_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3350tl c3350tr (by decide +kernel) c3350tl_closed c3350tr_closed
noncomputable def c3350 : VerifiedNonhalting4 := ⟨c3350M,
  GhostNGram.check_neverHalts c3350M c3350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3350t_closed)⟩
noncomputable def c3351M : Machine 4 := unpackMachine4 15297799457
noncomputable def c3351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30fffc0d0fcbcfc00c0cfc03c7033
noncomputable def c3351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3351t⟩
theorem c3351t_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351t.values = true := by
  decide +kernel
noncomputable def c3351 : VerifiedNonhalting4 := ⟨c3351M,
  GhostNGram.check_neverHalts c3351M c3351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3351t_closed)⟩
noncomputable def c3352M : Machine 4 := unpackMachine4 19137799457
noncomputable def c3352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffcf3f0ffcfff0cc3f2c0cc0f100c0cfcf034cf3
noncomputable def c3352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3352t⟩
theorem c3352t_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352t.values = true := by
  decide +kernel
noncomputable def c3352 : VerifiedNonhalting4 := ⟨c3352M,
  GhostNGram.check_neverHalts c3352M c3352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3352t_closed)⟩
noncomputable def c3353M : Machine 4 := unpackMachine4 21697799457
noncomputable def c3353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034ccd03c4ffcfff03f133f0ff0ffc3cf000c0cf00fc03fc
noncomputable def c3353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffc0ffc3ff3fff3cf03333cffcd0f34fcd0fcb03f
noncomputable def c3353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3353tl c3353tr
noncomputable def c3353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3353t⟩
theorem c3353tl_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tl.values = true := by
  decide +kernel
theorem c3353tr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tr.values = true := by
  decide +kernel
theorem c3353t_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3353tl c3353tr (by decide +kernel) c3353tl_closed c3353tr_closed
noncomputable def c3353 : VerifiedNonhalting4 := ⟨c3353M,
  GhostNGram.check_neverHalts c3353M c3353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3353t_closed)⟩
noncomputable def c3354M : Machine 4 := unpackMachine4 25537799457
noncomputable def c3354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cffcd0fcb03303c7c0d00c0cfc3ff3ccd
noncomputable def c3354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fff03f0fccff3ffcf0ff
noncomputable def c3354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3354tl c3354tr
noncomputable def c3354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3354t⟩
theorem c3354tl_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tl.values = true := by
  decide +kernel
theorem c3354tr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tr.values = true := by
  decide +kernel
theorem c3354t_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3354tl c3354tr (by decide +kernel) c3354tl_closed c3354tr_closed
noncomputable def c3354 : VerifiedNonhalting4 := ⟨c3354M,
  GhostNGram.check_neverHalts c3354M c3354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3354t_closed)⟩
noncomputable def c3355M : Machine 4 := unpackMachine4 1310615457
noncomputable def c3355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f0ffcf0c4c3c00c00f00fc0f3c
noncomputable def c3355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0fc8cce3f3bccd0fc7ff1f037fcd
noncomputable def c3355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3355tl c3355tr
noncomputable def c3355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3355t⟩
theorem c3355tl_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tl.values = true := by
  decide +kernel
theorem c3355tr_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tr.values = true := by
  decide +kernel
theorem c3355t_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3355tl c3355tr (by decide +kernel) c3355tl_closed c3355tr_closed
noncomputable def c3355 : VerifiedNonhalting4 := ⟨c3355M,
  GhostNGram.check_neverHalts c3355M c3355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3355t_closed)⟩
noncomputable def c3356M : Machine 4 := unpackMachine4 2590615457
noncomputable def c3356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff0343f2333bc3100c0c3c33f00f1
noncomputable def c3356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3356t⟩
theorem c3356t_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356t.values = true := by
  decide +kernel
noncomputable def c3356 : VerifiedNonhalting4 := ⟨c3356M,
  GhostNGram.check_neverHalts c3356M c3356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3356t_closed)⟩
noncomputable def c3357M : Machine 4 := unpackMachine4 3870615457
noncomputable def c3357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f20fc8ccef0c40f100c0c3c33f3c0d
noncomputable def c3357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3357t⟩
theorem c3357t_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357t.values = true := by
  decide +kernel
noncomputable def c3357 : VerifiedNonhalting4 := ⟨c3357M,
  GhostNGram.check_neverHalts c3357M c3357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3357t_closed)⟩
noncomputable def c3358M : Machine 4 := unpackMachine4 7710615457
noncomputable def c3358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0c3fc0dfc343f2f0c7f3100c0c3c33f00f1
noncomputable def c3358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3358t⟩
theorem c3358t_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358t.values = true := by
  decide +kernel
noncomputable def c3358 : VerifiedNonhalting4 := ⟨c3358M,
  GhostNGram.check_neverHalts c3358M c3358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3358t_closed)⟩
noncomputable def c3359M : Machine 4 := unpackMachine4 8990615457
noncomputable def c3359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f133f0ffc00c0c3c3cf0031
noncomputable def c3359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0fc8cce3f3bfcdf037f0df3340f2
noncomputable def c3359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3359tl c3359tr
noncomputable def c3359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3359t⟩
theorem c3359tl_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359tl.values = true := by
  decide +kernel
theorem c3359tr_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359tr.values = true := by
  decide +kernel
theorem c3359t_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3359tl c3359tr (by decide +kernel) c3359tl_closed c3359tr_closed
noncomputable def c3359 : VerifiedNonhalting4 := ⟨c3359M,
  GhostNGram.check_neverHalts c3359M c3359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3359t_closed)⟩
noncomputable def c3360M : Machine 4 := unpackMachine4 10270615457
noncomputable def c3360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c3f233380cdf037f0d00cbf3133f3c313cc003030c033030f00f1
noncomputable def c3360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3360t⟩
theorem c3360t_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360t.values = true := by
  decide +kernel
noncomputable def c3360 : VerifiedNonhalting4 := ⟨c3360M,
  GhostNGram.check_neverHalts c3360M c3360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3360t_closed)⟩
noncomputable def c3361M : Machine 4 := unpackMachine4 14110615457
noncomputable def c3361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4cfc3ff3c313fc0c3c00c033033c0f3c
noncomputable def c3361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3f23338fcef3343cdffc7c0dfc37fcd
noncomputable def c3361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3361tl c3361tr
noncomputable def c3361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3361t⟩
theorem c3361tl_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361tl.values = true := by
  decide +kernel
theorem c3361tr_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361tr.values = true := by
  decide +kernel
theorem c3361t_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3361tl c3361tr (by decide +kernel) c3361tl_closed c3361tr_closed
noncomputable def c3361 : VerifiedNonhalting4 := ⟨c3361M,
  GhostNGram.check_neverHalts c3361M c3361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3361t_closed)⟩
noncomputable def c3362M : Machine 4 := unpackMachine4 16670615457
noncomputable def c3362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f333bcf20fcbccef037c3103c7c3c00c0c3c33f0cf2
noncomputable def c3362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3362t⟩
theorem c3362t_closed : every (GhostNGram.checkLocal c3362M c3362S 1) c3362t.values = true := by
  decide +kernel
noncomputable def c3362 : VerifiedNonhalting4 := ⟨c3362M,
  GhostNGram.check_neverHalts c3362M c3362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3362t_closed)⟩
noncomputable def c3363M : Machine 4 := unpackMachine4 20510615457
noncomputable def c3363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f13cf0cfc00c00f030f0ffc
noncomputable def c3363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fc8cce3f3bccdffc7c0dfc37fcd
noncomputable def c3363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3363tl c3363tr
noncomputable def c3363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3363t⟩
theorem c3363tl_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363tl.values = true := by
  decide +kernel
theorem c3363tr_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363tr.values = true := by
  decide +kernel
theorem c3363t_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3363tl c3363tr (by decide +kernel) c3363tl_closed c3363tr_closed
noncomputable def c3363 : VerifiedNonhalting4 := ⟨c3363M,
  GhostNGram.check_neverHalts c3363M c3363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3363t_closed)⟩
noncomputable def c3364M : Machine 4 := unpackMachine4 21790615457
noncomputable def c3364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0cffc0dfc343f2f0c7f3100c0c3c33f00f1
noncomputable def c3364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3364t⟩
theorem c3364t_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364t.values = true := by
  decide +kernel
noncomputable def c3364 : VerifiedNonhalting4 := ⟨c3364M,
  GhostNGram.check_neverHalts c3364M c3364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3364t_closed)⟩
noncomputable def c3365M : Machine 4 := unpackMachine4 23070615457
noncomputable def c3365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4cfc00c0c3c3cf0ffc
noncomputable def c3365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fc8cce3f3bfcdf037f0df3340f2
noncomputable def c3365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3365tl c3365tr
noncomputable def c3365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3365t⟩
theorem c3365tl_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365tl.values = true := by
  decide +kernel
theorem c3365tr_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365tr.values = true := by
  decide +kernel
theorem c3365t_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3365tl c3365tr (by decide +kernel) c3365tl_closed c3365tr_closed
noncomputable def c3365 : VerifiedNonhalting4 := ⟨c3365M,
  GhostNGram.check_neverHalts c3365M c3365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3365t_closed)⟩
noncomputable def c3366M : Machine 4 := unpackMachine4 2622615457
noncomputable def c3366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0f3c0cdf037f0d0fcbc31fcc4c3c00c033033f00f1
noncomputable def c3366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3366t⟩
theorem c3366t_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366t.values = true := by
  decide +kernel
noncomputable def c3366 : VerifiedNonhalting4 := ⟨c3366M,
  GhostNGram.check_neverHalts c3366M c3366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3366t_closed)⟩
noncomputable def c3367M : Machine 4 := unpackMachine4 7742615457
noncomputable def c3367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3c31fcc4f3c00c033030f0cfc
noncomputable def c3367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fc8cfe3ffbccdffc7c0dfc37fcd
noncomputable def c3367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3367tl c3367tr
noncomputable def c3367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3367t⟩
theorem c3367tl_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tl.values = true := by
  decide +kernel
theorem c3367tr_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tr.values = true := by
  decide +kernel
theorem c3367t_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3367tl c3367tr (by decide +kernel) c3367tl_closed c3367tr_closed
noncomputable def c3367 : VerifiedNonhalting4 := ⟨c3367M,
  GhostNGram.check_neverHalts c3367M c3367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3367t_closed)⟩
noncomputable def c3368M : Machine 4 := unpackMachine4 9022615457
noncomputable def c3368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4331fcc40f133f0ffc00c0c3c3cf3c31
noncomputable def c3368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fc8cfe3ffbfcdf037f0df3340f2
noncomputable def c3368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3368tl c3368tr
noncomputable def c3368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3368t⟩
theorem c3368tl_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tl.values = true := by
  decide +kernel
theorem c3368tr_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tr.values = true := by
  decide +kernel
theorem c3368t_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3368tl c3368tr (by decide +kernel) c3368tl_closed c3368tr_closed
noncomputable def c3368 : VerifiedNonhalting4 := ⟨c3368M,
  GhostNGram.check_neverHalts c3368M c3368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3368t_closed)⟩
noncomputable def c3369M : Machine 4 := unpackMachine4 10302615457
noncomputable def c3369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4cfc3ff3c313fc0c3c00c033033c0f3c
noncomputable def c3369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f3c3320fc8cfef3343cdffc7c0dfc37fcd
noncomputable def c3369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3369tl c3369tr
noncomputable def c3369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3369t⟩
theorem c3369tl_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tl.values = true := by
  decide +kernel
theorem c3369tr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tr.values = true := by
  decide +kernel
theorem c3369t_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3369tl c3369tr (by decide +kernel) c3369tl_closed c3369tr_closed
noncomputable def c3369 : VerifiedNonhalting4 := ⟨c3369M,
  GhostNGram.check_neverHalts c3369M c3369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3369t_closed)⟩
noncomputable def c3370M : Machine 4 := unpackMachine4 14142615457
noncomputable def c3370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0343f233fbc3100c0c3c33f00f1
noncomputable def c3370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3370t⟩
theorem c3370t_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370t.values = true := by
  decide +kernel
noncomputable def c3370 : VerifiedNonhalting4 := ⟨c3370M,
  GhostNGram.check_neverHalts c3370M c3370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3370t_closed)⟩
noncomputable def c3371M : Machine 4 := unpackMachine4 16702615457
noncomputable def c3371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0343f233fbc3100c0c3c33f00f1
noncomputable def c3371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3371t⟩
theorem c3371t_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371t.values = true := by
  decide +kernel
noncomputable def c3371 : VerifiedNonhalting4 := ⟨c3371M,
  GhostNGram.check_neverHalts c3371M c3371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3371t_closed)⟩
noncomputable def c3372M : Machine 4 := unpackMachine4 20542615457
noncomputable def c3372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf13ff3c3103c4f3c00c03f030f0cfc
noncomputable def c3372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ffbfcdffc7c0df3343f2
noncomputable def c3372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3372tl c3372tr
noncomputable def c3372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3372t⟩
theorem c3372tl_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372tl.values = true := by
  decide +kernel
theorem c3372tr_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372tr.values = true := by
  decide +kernel
theorem c3372t_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3372tl c3372tr (by decide +kernel) c3372tl_closed c3372tr_closed
noncomputable def c3372 : VerifiedNonhalting4 := ⟨c3372M,
  GhostNGram.check_neverHalts c3372M c3372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3372t_closed)⟩
noncomputable def c3373M : Machine 4 := unpackMachine4 21822615457
noncomputable def c3373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3103c4cfc00c0c3c3cf0ffc
noncomputable def c3373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ffbfcdffc7c0df3343f2
noncomputable def c3373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3373tl c3373tr
noncomputable def c3373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3373t⟩
theorem c3373tl_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tl.values = true := by
  decide +kernel
theorem c3373tr_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tr.values = true := by
  decide +kernel
theorem c3373t_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3373tl c3373tr (by decide +kernel) c3373tl_closed c3373tr_closed
noncomputable def c3373 : VerifiedNonhalting4 := ⟨c3373M,
  GhostNGram.check_neverHalts c3373M c3373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3373t_closed)⟩
noncomputable def c3374M : Machine 4 := unpackMachine4 23102615457
noncomputable def c3374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ffbfcdf037ccd0fcbcf1f0c40f133f003030f0f3c3ff3ff1
noncomputable def c3374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3374t⟩
theorem c3374t_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374t.values = true := by
  decide +kernel
noncomputable def c3374 : VerifiedNonhalting4 := ⟨c3374M,
  GhostNGram.check_neverHalts c3374M c3374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3374t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
