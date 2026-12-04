import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3372M : Machine 4 := unpackMachine4 1087428477
noncomputable def c3372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f10f34fcc33303cc03c4ff03030cf000c00f00fc0f0c
noncomputable def c3372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcf3fec3f83fe33cf03eccfb0f20ccb332cfc80fe
noncomputable def c3372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3372tl c3372tr
noncomputable def c3372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3372t⟩
theorem c3372tl_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372tl.values = true := by
  decide +kernel
theorem c3372tr_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372tr.values = true := by
  decide +kernel
theorem c3372t_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3372tl c3372tr (by decide +kernel) c3372tl_closed c3372tr_closed
noncomputable def c3372 : VerifiedNonhalting4 := ⟨c3372M,
  GhostNGram.check_neverHalts c3372M c3372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3372t_closed)⟩
noncomputable def c3373M : Machine 4 := unpackMachine4 1151428477
noncomputable def c3373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f34ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c3373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf0fecff8cf3cfcb03e0ccb332c3cb33e
noncomputable def c3373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3373tl c3373tr
noncomputable def c3373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3373t⟩
theorem c3373tl_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tl.values = true := by
  decide +kernel
theorem c3373tr_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tr.values = true := by
  decide +kernel
theorem c3373t_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3373tl c3373tr (by decide +kernel) c3373tl_closed c3373tr_closed
noncomputable def c3373 : VerifiedNonhalting4 := ⟨c3373M,
  GhostNGram.check_neverHalts c3373M c3373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3373t_closed)⟩
noncomputable def c3374M : Machine 4 := unpackMachine4 1215428477
noncomputable def c3374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdc0c80f13330fcc0fc4ff03030cf000c00f00fc0f0c
noncomputable def c3374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30ffb3fe33cf03eccf83f2cccb0f2cfcb0fe
noncomputable def c3374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3374tl c3374tr
noncomputable def c3374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3374t⟩
theorem c3374tl_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374tl.values = true := by
  decide +kernel
theorem c3374tr_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374tr.values = true := by
  decide +kernel
theorem c3374t_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3374tl c3374tr (by decide +kernel) c3374tl_closed c3374tr_closed
noncomputable def c3374 : VerifiedNonhalting4 := ⟨c3374M,
  GhostNGram.check_neverHalts c3374M c3374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3374t_closed)⟩
noncomputable def c3375M : Machine 4 := unpackMachine4 69836477
noncomputable def c3375tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ccc033c3f0c0fc0c3f0c003030f0cc3c000f0000c30030c03c003f0
noncomputable def c3375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc4c3f1303c7c0f100fc7f3cc003c733cccc33033cc3cf3300f1
noncomputable def c3375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c3375tll c3375tlr
noncomputable def c3375trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f37c3cdfffc403cdc0f343ff1cffc4cff103fc70ff1f3fc4fff1
noncomputable def c3375trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0fff03f3c0c3f03cfc0c0f03c3c0cc0ce300c8c00ef0338cf03
noncomputable def c3375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c3375trl c3375trr
noncomputable def c3375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c3375tl c3375tr
noncomputable def c3375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3375t⟩
theorem c3375tll_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375tll.values = true := by
  decide +kernel
theorem c3375tlr_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375tlr.values = true := by
  decide +kernel
theorem c3375tl_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c3375tll c3375tlr (by decide +kernel) c3375tll_closed c3375tlr_closed
theorem c3375trl_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375trl.values = true := by
  decide +kernel
theorem c3375trr_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375trr.values = true := by
  decide +kernel
theorem c3375tr_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c3375trl c3375trr (by decide +kernel) c3375trl_closed c3375trr_closed
theorem c3375t_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c3375tl c3375tr (by decide +kernel) c3375tl_closed c3375tr_closed
noncomputable def c3375 : VerifiedNonhalting4 := ⟨c3375M,
  GhostNGram.check_neverHalts c3375M c3375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3375t_closed)⟩
noncomputable def c3376M : Machine 4 := unpackMachine4 73036477
noncomputable def c3376tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc030c3f0f0fc330f0000c300300c3c003f0
noncomputable def c3376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc7c0f103fc400f10cf30f3ccfcf30c0f1
noncomputable def c3376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c3376tll c3376tlr
noncomputable def c3376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc0f3f033fc0c0f033000fc0030fc0cc0cef0f34c03200f34fff1fffc7000d30f37c0ce
noncomputable def c3376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c3376tl c3376tr
noncomputable def c3376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3376t⟩
theorem c3376tll_closed : every (GhostNGram.checkLocal c3376M c3376S 2) c3376tll.values = true := by
  decide +kernel
theorem c3376tlr_closed : every (GhostNGram.checkLocal c3376M c3376S 2) c3376tlr.values = true := by
  decide +kernel
theorem c3376tl_closed : every (GhostNGram.checkLocal c3376M c3376S 2) c3376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c3376tll c3376tlr (by decide +kernel) c3376tll_closed c3376tlr_closed
theorem c3376tr_closed : every (GhostNGram.checkLocal c3376M c3376S 2) c3376tr.values = true := by
  decide +kernel
theorem c3376t_closed : every (GhostNGram.checkLocal c3376M c3376S 2) c3376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c3376tl c3376tr (by decide +kernel) c3376tl_closed c3376tr_closed
noncomputable def c3376 : VerifiedNonhalting4 := ⟨c3376M,
  GhostNGram.check_neverHalts c3376M c3376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3376t_closed)⟩
noncomputable def c3377M : Machine 4 := unpackMachine4 76236477
noncomputable def c3377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33330ccf0fc303f030fc0300ccc3c3c0f00c3c300f0000c000f0303c003f0
noncomputable def c3377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc4f3f1f0fc703f130fc433f1c03c7f3cc003c733ccfc33033cc3cf3003f1
noncomputable def c3377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c3377tll c3377tlr
noncomputable def c3377trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcb003230f3403cdc0f37c3cd3ffc43ff1cffc4cff103fc70ff1f3fc7fff1
noncomputable def c3377trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff03ffc0c3f0333c0fcf03cfc0fc0ce03c0fc00ec0038c00e3033b0f03
noncomputable def c3377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3377trl c3377trr
noncomputable def c3377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c3377tl c3377tr
noncomputable def c3377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3377t⟩
theorem c3377tll_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377tll.values = true := by
  decide +kernel
theorem c3377tlr_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377tlr.values = true := by
  decide +kernel
theorem c3377tl_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c3377tll c3377tlr (by decide +kernel) c3377tll_closed c3377tlr_closed
theorem c3377trl_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377trl.values = true := by
  decide +kernel
theorem c3377trr_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377trr.values = true := by
  decide +kernel
theorem c3377tr_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3377trl c3377trr (by decide +kernel) c3377trl_closed c3377trr_closed
theorem c3377t_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c3377tl c3377tr (by decide +kernel) c3377tl_closed c3377tr_closed
noncomputable def c3377 : VerifiedNonhalting4 := ⟨c3377M,
  GhostNGram.check_neverHalts c3377M c3377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3377t_closed)⟩
noncomputable def c3378M : Machine 4 := unpackMachine4 85836477
noncomputable def c3378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f300f13030f0c3330cf00fc0f3000c0c3003c0ff0
noncomputable def c3378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce0c0f00ecc3b0cecccb0f203343cdc0cb3f2
noncomputable def c3378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3378tl c3378tr
noncomputable def c3378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3378t⟩
theorem c3378tl_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tl.values = true := by
  decide +kernel
theorem c3378tr_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tr.values = true := by
  decide +kernel
theorem c3378t_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3378tl c3378tr (by decide +kernel) c3378tl_closed c3378tr_closed
noncomputable def c3378 : VerifiedNonhalting4 := ⟨c3378M,
  GhostNGram.check_neverHalts c3378M c3378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3378t_closed)⟩
noncomputable def c3379M : Machine 4 := unpackMachine4 92236477
noncomputable def c3379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f10f34fcc0330ccc03c4ff03030cf000c00f00fc0f0c
noncomputable def c3379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0c0f30ec03830ec33b0f2cfcb332c0c8c323cc800e
noncomputable def c3379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3379tl c3379tr
noncomputable def c3379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3379t⟩
theorem c3379tl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tl.values = true := by
  decide +kernel
theorem c3379tr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tr.values = true := by
  decide +kernel
theorem c3379t_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3379tl c3379tr (by decide +kernel) c3379tl_closed c3379tr_closed
noncomputable def c3379 : VerifiedNonhalting4 := ⟨c3379M,
  GhostNGram.check_neverHalts c3379M c3379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3379t_closed)⟩
noncomputable def c3380M : Machine 4 := unpackMachine4 101836477
noncomputable def c3380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc43ff1fcf3033cc3cf3000f10c030c3f0f0fc330f0000c030f000fc3300c
noncomputable def c3380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff03ffc0c3f03f03f80f03cfc0fc3cd300c803cd3ffc7fff130f34c0fe
noncomputable def c3380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c3380tl c3380tr
noncomputable def c3380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3380t⟩
theorem c3380tl_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380tl.values = true := by
  decide +kernel
theorem c3380tr_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380tr.values = true := by
  decide +kernel
theorem c3380t_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c3380tl c3380tr (by decide +kernel) c3380tl_closed c3380tr_closed
noncomputable def c3380 : VerifiedNonhalting4 := ⟨c3380M,
  GhostNGram.check_neverHalts c3380M c3380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3380t_closed)⟩
noncomputable def c3381M : Machine 4 := unpackMachine4 108236477
noncomputable def c3381tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30333c0cc0c03000ccc033303f030fc330f0000c030f000fc3c3f0
noncomputable def c3381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3fc43ff103fc70ff133fc7f3cc003c733cccc33033cc3cf3300f1
noncomputable def c3381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c3381tll c3381tlr
noncomputable def c3381trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfb003e0c0cb30323c0c8c3cdf0f3403cd3ffc7fff1c0f34c032
noncomputable def c3381trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff03ffc0fcf030fc0f3f0303c0f0f03cc0f8c0fef03f8cf03
noncomputable def c3381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c3381trl c3381trr
noncomputable def c3381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c3381tl c3381tr
noncomputable def c3381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3381t⟩
theorem c3381tll_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381tll.values = true := by
  decide +kernel
theorem c3381tlr_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381tlr.values = true := by
  decide +kernel
theorem c3381tl_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c3381tll c3381tlr (by decide +kernel) c3381tll_closed c3381tlr_closed
theorem c3381trl_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381trl.values = true := by
  decide +kernel
theorem c3381trr_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381trr.values = true := by
  decide +kernel
theorem c3381tr_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c3381trl c3381trr (by decide +kernel) c3381trl_closed c3381trr_closed
theorem c3381t_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c3381tl c3381tr (by decide +kernel) c3381tl_closed c3381tr_closed
noncomputable def c3381 : VerifiedNonhalting4 := ⟨c3381M,
  GhostNGram.check_neverHalts c3381M c3381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3381t_closed)⟩
noncomputable def c3382M : Machine 4 := unpackMachine4 117836477
noncomputable def c3382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f0fecffb0320fc43cdc0f8fcc3030ccc0fc003003c0cf03fc00f1
noncomputable def c3382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3382t⟩
theorem c3382t_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382t.values = true := by
  decide +kernel
noncomputable def c3382 : VerifiedNonhalting4 := ⟨c3382M,
  GhostNGram.check_neverHalts c3382M c3382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3382t_closed)⟩
noncomputable def c3383M : Machine 4 := unpackMachine4 124236477
noncomputable def c3383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43cc3f300f10fc0c0c00c00f033c0ccc
noncomputable def c3383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0fe0ffb3fe3fcb03ec0c8cf20fc80fe
noncomputable def c3383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3383tl c3383tr
noncomputable def c3383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3383t⟩
theorem c3383tl_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tl.values = true := by
  decide +kernel
theorem c3383tr_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tr.values = true := by
  decide +kernel
theorem c3383t_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3383tl c3383tr (by decide +kernel) c3383tl_closed c3383tr_closed
noncomputable def c3383 : VerifiedNonhalting4 := ⟨c3383M,
  GhostNGram.check_neverHalts c3383M c3383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3383t_closed)⟩
noncomputable def c3384M : Machine 4 := unpackMachine4 127436477
noncomputable def c3384tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f00c3c330f000fc0c0f0000c000f0c03c3c0f0
noncomputable def c3384tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330c0ccf0333c00cf0fc3000c30030300c
noncomputable def c3384tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c3384tlll c3384tllr
noncomputable def c3384tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c7f3cc003c733cc3c333f0cc0cf30f3cc
noncomputable def c3384tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4f3f1fcfc433f1c0fc4c3f1f0fc733f1
noncomputable def c3384tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c3384tlrl c3384tlrr
noncomputable def c3384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c3384tll c3384tlr
noncomputable def c3384trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cdfffc403cdc0f373ff133fc7cff10ffc4fff1
noncomputable def c3384trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fbc03e303fb003e000cb0032300c8c03e
noncomputable def c3384trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c3384trll c3384trlr
noncomputable def c3384trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030cff03ffc0c3f03c3c0ccf03f3c0f3f03
noncomputable def c3384trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0f33c33cf0ff0c30c30f30c33c30c33c3
noncomputable def c3384trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245955) c3384trrl c3384trrr
noncomputable def c3384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3843) c3384trl c3384trr
noncomputable def c3384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c3384tl c3384tr
noncomputable def c3384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3384t⟩
theorem c3384tlll_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384tlll.values = true := by
  decide +kernel
theorem c3384tllr_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384tllr.values = true := by
  decide +kernel
theorem c3384tll_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c3384tlll c3384tllr (by decide +kernel) c3384tlll_closed c3384tllr_closed
theorem c3384tlrl_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384tlrl.values = true := by
  decide +kernel
theorem c3384tlrr_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384tlrr.values = true := by
  decide +kernel
theorem c3384tlr_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c3384tlrl c3384tlrr (by decide +kernel) c3384tlrl_closed c3384tlrr_closed
theorem c3384tl_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c3384tll c3384tlr (by decide +kernel) c3384tll_closed c3384tlr_closed
theorem c3384trll_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384trll.values = true := by
  decide +kernel
theorem c3384trlr_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384trlr.values = true := by
  decide +kernel
theorem c3384trl_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c3384trll c3384trlr (by decide +kernel) c3384trll_closed c3384trlr_closed
theorem c3384trrl_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384trrl.values = true := by
  decide +kernel
theorem c3384trrr_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384trrr.values = true := by
  decide +kernel
theorem c3384trr_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245955) c3384trrl c3384trrr (by decide +kernel) c3384trrl_closed c3384trrr_closed
theorem c3384tr_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3843) c3384trl c3384trr (by decide +kernel) c3384trl_closed c3384trr_closed
theorem c3384t_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c3384tl c3384tr (by decide +kernel) c3384tl_closed c3384tr_closed
noncomputable def c3384 : VerifiedNonhalting4 := ⟨c3384M,
  GhostNGram.check_neverHalts c3384M c3384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3384t_closed)⟩
noncomputable def c3385M : Machine 4 := unpackMachine4 133836477
noncomputable def c3385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1cc03030cccc33330f0000c300300c3c0300c
noncomputable def c3385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f03300380f030fc0cc3cd00fc4c3f100f34c032
noncomputable def c3385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c3385tl c3385tr
noncomputable def c3385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c3385t⟩
theorem c3385tl_closed : every (GhostNGram.checkLocal c3385M c3385S 2) c3385tl.values = true := by
  decide +kernel
theorem c3385tr_closed : every (GhostNGram.checkLocal c3385M c3385S 2) c3385tr.values = true := by
  decide +kernel
theorem c3385t_closed : every (GhostNGram.checkLocal c3385M c3385S 2) c3385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c3385tl c3385tr (by decide +kernel) c3385tl_closed c3385tr_closed
noncomputable def c3385 : VerifiedNonhalting4 := ⟨c3385M,
  GhostNGram.check_neverHalts c3385M c3385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3385t_closed)⟩
noncomputable def c3386M : Machine 4 := unpackMachine4 137036477
noncomputable def c3386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc400d03c70f10fc4ccc3f30cf000c0c303030031
noncomputable def c3386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03000f0030c0f00ec33b3cdc3343cdc0cb3ce
noncomputable def c3386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3386tl c3386tr
noncomputable def c3386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3386t⟩
theorem c3386tl_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386tl.values = true := by
  decide +kernel
theorem c3386tr_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386tr.values = true := by
  decide +kernel
theorem c3386t_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3386tl c3386tr (by decide +kernel) c3386tl_closed c3386tr_closed
noncomputable def c3386 : VerifiedNonhalting4 := ⟨c3386M,
  GhostNGram.check_neverHalts c3386M c3386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3386t_closed)⟩
noncomputable def c3387M : Machine 4 := unpackMachine4 140236477
noncomputable def c3387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c330f0ccfc33030f0000c0c0f0f03c0300c
noncomputable def c3387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03300c8c00ef003803cd0cfc4f3f1fcfc70032
noncomputable def c3387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c3387tl c3387tr
noncomputable def c3387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3387t⟩
theorem c3387tl_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387tl.values = true := by
  decide +kernel
theorem c3387tr_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387tr.values = true := by
  decide +kernel
theorem c3387t_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c3387tl c3387tr (by decide +kernel) c3387tl_closed c3387tr_closed
noncomputable def c3387 : VerifiedNonhalting4 := ⟨c3387M,
  GhostNGram.check_neverHalts c3387M c3387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3387t_closed)⟩
noncomputable def c3388M : Machine 4 := unpackMachine4 143436477
noncomputable def c3388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f10033400f1c03c403f10c03030cc000c030300c3c00031
noncomputable def c3388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0333c0f030330c0c0f033003b000300f3703cd300c80303
noncomputable def c3388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c3388tl c3388tr
noncomputable def c3388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c3388t⟩
theorem c3388tl_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tl.values = true := by
  decide +kernel
theorem c3388tr_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tr.values = true := by
  decide +kernel
theorem c3388t_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c3388tl c3388tr (by decide +kernel) c3388tl_closed c3388tr_closed
noncomputable def c3388 : VerifiedNonhalting4 := ⟨c3388M,
  GhostNGram.check_neverHalts c3388M c3388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3388t_closed)⟩
noncomputable def c3389M : Machine 4 := unpackMachine4 149836477
noncomputable def c3389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c3389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f30ec33b3cec3cb3f20f37032cccb00e
noncomputable def c3389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3389tl c3389tr
noncomputable def c3389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3389t⟩
theorem c3389tl_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tl.values = true := by
  decide +kernel
theorem c3389tr_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tr.values = true := by
  decide +kernel
theorem c3389t_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3389tl c3389tr (by decide +kernel) c3389tl_closed c3389tr_closed
noncomputable def c3389 : VerifiedNonhalting4 := ⟨c3389M,
  GhostNGram.check_neverHalts c3389M c3389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3389t_closed)⟩
noncomputable def c3390M : Machine 4 := unpackMachine4 156236477
noncomputable def c3390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd00c80f13330fcc0fc4c0c3c30cf000c00f03fc00cc
noncomputable def c3390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf383030c3b30ec33b3f20038f3230cb332c3cb00e
noncomputable def c3390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3390tl c3390tr
noncomputable def c3390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3390t⟩
theorem c3390tl_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tl.values = true := by
  decide +kernel
theorem c3390tr_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tr.values = true := by
  decide +kernel
theorem c3390t_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3390tl c3390tr (by decide +kernel) c3390tl_closed c3390tr_closed
noncomputable def c3390 : VerifiedNonhalting4 := ⟨c3390M,
  GhostNGram.check_neverHalts c3390M c3390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3390t_closed)⟩
noncomputable def c3391M : Machine 4 := unpackMachine4 159436477
noncomputable def c3391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc703103c70f13030ccc00c0c3033c0fcc
noncomputable def c3391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f3ce300c303c0cb00ec3343cdcf370ce
noncomputable def c3391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3391tl c3391tr
noncomputable def c3391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3391t⟩
theorem c3391tl_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tl.values = true := by
  decide +kernel
theorem c3391tr_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tr.values = true := by
  decide +kernel
theorem c3391t_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3391tl c3391tr (by decide +kernel) c3391tl_closed c3391tr_closed
noncomputable def c3391 : VerifiedNonhalting4 := ⟨c3391M,
  GhostNGram.check_neverHalts c3391M c3391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3391t_closed)⟩
noncomputable def c3392M : Machine 4 := unpackMachine4 165836477
noncomputable def c3392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13030ccc00c0c3033c0fcc
noncomputable def c3392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f3fe0c0f303c0cb03ec3343cdcf370fe
noncomputable def c3392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3392tl c3392tr
noncomputable def c3392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3392t⟩
theorem c3392tl_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392tl.values = true := by
  decide +kernel
theorem c3392tr_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392tr.values = true := by
  decide +kernel
theorem c3392t_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3392tl c3392tr (by decide +kernel) c3392tl_closed c3392tr_closed
noncomputable def c3392 : VerifiedNonhalting4 := ⟨c3392M,
  GhostNGram.check_neverHalts c3392M c3392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3392t_closed)⟩
noncomputable def c3393M : Machine 4 := unpackMachine4 172236477
noncomputable def c3393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1c0fc430cc003c700f10033300cc000c030f00c030c0cc
noncomputable def c3393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c0cc03e03c0f0f03cc0c8003ec0f34c0320c0cb003e
noncomputable def c3393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c3393tl c3393tr
noncomputable def c3393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c3393t⟩
theorem c3393tl_closed : every (GhostNGram.checkLocal c3393M c3393S 2) c3393tl.values = true := by
  decide +kernel
theorem c3393tr_closed : every (GhostNGram.checkLocal c3393M c3393S 2) c3393tr.values = true := by
  decide +kernel
theorem c3393t_closed : every (GhostNGram.checkLocal c3393M c3393S 2) c3393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c3393tl c3393tr (by decide +kernel) c3393tl_closed c3393tr_closed
noncomputable def c3393 : VerifiedNonhalting4 := ⟨c3393M,
  GhostNGram.check_neverHalts c3393M c3393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3393t_closed)⟩
noncomputable def c3394M : Machine 4 := unpackMachine4 175436477
noncomputable def c3394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c403f1cc330c031003c4300ccc03030f0000c33030cc3c030cc
noncomputable def c3394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03cfc0c3303ccc0c0f03300c8c03e3033403cd30f373003
noncomputable def c3394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c3394tl c3394tr
noncomputable def c3394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c3394t⟩
theorem c3394tl_closed : every (GhostNGram.checkLocal c3394M c3394S 2) c3394tl.values = true := by
  decide +kernel
theorem c3394tr_closed : every (GhostNGram.checkLocal c3394M c3394S 2) c3394tr.values = true := by
  decide +kernel
theorem c3394t_closed : every (GhostNGram.checkLocal c3394M c3394S 2) c3394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c3394tl c3394tr (by decide +kernel) c3394tl_closed c3394tr_closed
noncomputable def c3394 : VerifiedNonhalting4 := ⟨c3394M,
  GhostNGram.check_neverHalts c3394M c3394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3394t_closed)⟩
noncomputable def c3395M : Machine 4 := unpackMachine4 181836477
noncomputable def c3395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8303c0f83cdc0cb0fe03c4ccc3f30ff000c0cf030303f1
noncomputable def c3395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3395t⟩
theorem c3395t_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395t.values = true := by
  decide +kernel
noncomputable def c3395 : VerifiedNonhalting4 := ⟨c3395M,
  GhostNGram.check_neverHalts c3395M c3395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3395t_closed)⟩
noncomputable def c3396M : Machine 4 := unpackMachine4 188236477
noncomputable def c3396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34fcc03c43f13030ccc00c0cf00fc03cc
noncomputable def c3396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c3f83fecffb03e33c83f23fc80fe
noncomputable def c3396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3396tl c3396tr
noncomputable def c3396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3396t⟩
theorem c3396tl_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tl.values = true := by
  decide +kernel
theorem c3396tr_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tr.values = true := by
  decide +kernel
theorem c3396t_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3396tl c3396tr (by decide +kernel) c3396tl_closed c3396tr_closed
noncomputable def c3396 : VerifiedNonhalting4 := ⟨c3396M,
  GhostNGram.check_neverHalts c3396M c3396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3396t_closed)⟩
noncomputable def c3397M : Machine 4 := unpackMachine4 191436477
noncomputable def c3397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d03343f103c70f1cfc4ccc3f30cf000c0c303033031
noncomputable def c3397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc30c0f3033c0f0fecffb0320f373cdc0f8c03
noncomputable def c3397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3397tl c3397tr
noncomputable def c3397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3397t⟩
theorem c3397tl_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tl.values = true := by
  decide +kernel
theorem c3397tr_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tr.values = true := by
  decide +kernel
theorem c3397t_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3397tl c3397tr (by decide +kernel) c3397tl_closed c3397tr_closed
noncomputable def c3397 : VerifiedNonhalting4 := ⟨c3397M,
  GhostNGram.check_neverHalts c3397M c3397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3397t_closed)⟩
noncomputable def c3398M : Machine 4 := unpackMachine4 197836477
noncomputable def c3398tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa8001d4d28aa00075342aae001daa28ab80076a8baae001daa00001db3ca000013ccf280002800050c000000006028aa0000180a2ae000143000280076a8
noncomputable def c3398tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaa93ccf2e0aabcf33cb8000b3ccf2e0aaa4f33cb8a2a93ccf2e0aab9db3cb8a2ae76cf2e28aa1db3cb8000a76cf2e0aaa1db3cb8baa876cf2e2eab9db3cb8
noncomputable def c3398tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206729987380) c3398tlll c3398tllr
noncomputable def c3398tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa2a93ccd592eaa4f33564baae76cd590002cf335642aa93ccd592eaa1db35642aae76cd590aaa1db3564baaf3ccf2e00029db3564a2a876cd5928ab9db3564
noncomputable def c3398tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5514d9e6f455753679bd1000199e60555450003bd10154d9e6f440006679281000003b60540000003281a2af3ccd592eabcf335640000d9e4a040003679815
noncomputable def c3398tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733314495844) c3398tlrl c3398tlrr
noncomputable def c3398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794898799800) c3398tll c3398tlr
noncomputable def c3398trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d599e6174055000038255d4d9e6174055667985d551599e617557500ed85d0154d9e617405500ed85d551599e6f455756679bd1551403b6175545367985d
noncomputable def c3398trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15d99e670954766799c2551cd9e670957736799c2001199e670957700ed9c20010d9e670805700ed9c25514000287800400ed9c2551c03b670805736799c2
noncomputable def c3398trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474515960706) c3398trll c3398trlr
noncomputable def c3398trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13cc100c0029db072b551599e69395756679a4e000076c100d5453679a4e55d4d9e693957500eda4e015403b693954500eda4e0154d9e69380556679a4e
noncomputable def c3398trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa2af3cc1caeeabcf3072ba2a93cc1caeeaa4f3072b2aaf3cc1caeeab9db072b000b3cc1cacaab9db072ba2a876c1caeeaa1db072ba2ae76c1cacaaa4f3072b
noncomputable def c3398trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732859926315) c3398trrl c3398trrr
noncomputable def c3398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1475160283586) c3398trl c3398trr
noncomputable def c3398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22924467153) c3398tl c3398tr
noncomputable def c3398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x199e5b3ccf333b6603b40038000), (unpackWindows 11 3 5 0x1755e8ab9557baa94550aaa2aea551402a80028000), c3398t⟩
theorem c3398tlll_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398tlll.values = true := by
  decide +kernel
theorem c3398tllr_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398tllr.values = true := by
  decide +kernel
theorem c3398tll_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206729987380) c3398tlll c3398tllr (by decide +kernel) c3398tlll_closed c3398tllr_closed
theorem c3398tlrl_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398tlrl.values = true := by
  decide +kernel
theorem c3398tlrr_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398tlrr.values = true := by
  decide +kernel
theorem c3398tlr_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733314495844) c3398tlrl c3398tlrr (by decide +kernel) c3398tlrl_closed c3398tlrr_closed
theorem c3398tl_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794898799800) c3398tll c3398tlr (by decide +kernel) c3398tll_closed c3398tlr_closed
theorem c3398trll_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398trll.values = true := by
  decide +kernel
theorem c3398trlr_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398trlr.values = true := by
  decide +kernel
theorem c3398trl_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474515960706) c3398trll c3398trlr (by decide +kernel) c3398trll_closed c3398trlr_closed
theorem c3398trrl_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398trrl.values = true := by
  decide +kernel
theorem c3398trrr_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398trrr.values = true := by
  decide +kernel
theorem c3398trr_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732859926315) c3398trrl c3398trrr (by decide +kernel) c3398trrl_closed c3398trrr_closed
theorem c3398tr_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1475160283586) c3398trl c3398trr (by decide +kernel) c3398trl_closed c3398trr_closed
theorem c3398t_closed : every (GhostNGram.checkLocal c3398M c3398S 2) c3398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22924467153) c3398tl c3398tr (by decide +kernel) c3398tl_closed c3398tr_closed
noncomputable def c3398 : VerifiedNonhalting4 := ⟨c3398M,
  GhostNGram.check_neverHalts c3398M c3398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3398t_closed)⟩
noncomputable def c3399M : Machine 4 := unpackMachine4 201036477
noncomputable def c3399tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c6200555d231880155742c5401d7ba23150075ee8015403d7ba000280077a82c540057ba0002800050c000000006015828000180000077d7a823150015ee8
noncomputable def c3399tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22ac0000b1d01620af62a62ac000060d8ab0000e45400000ef9158ab00000a0400000032818c6201d55d005880f5574000a77d55d00003ebd281
noncomputable def c3399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762491393396) c3399tll c3399tlr
noncomputable def c3399trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1003beb2a3150000c568ab40002ac8aad0007ab28ab4000eb280029ebd8a92ab0001d8f4b188ebd8a98c620af62a40588ebd8a98c623af62a40550000382
noncomputable def c3399trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb150016d638c54005b58c05500ecd632c5401cb58e3150072d63000077c900cb15000cd632c54001f15805500efc568ab40002b6a315000cd63
noncomputable def c3399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2410818845782) c3399trl c3399trr
noncomputable def c3399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762493786281) c3399tl c3399tr
noncomputable def c3399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3bea03d403a801501de001c0018000), (unpackWindows 9 3 5 0x45588c6258c4058c62a2c5402a80028000), c3399t⟩
theorem c3399tll_closed : every (GhostNGram.checkLocal c3399M c3399S 2) c3399tll.values = true := by
  decide +kernel
theorem c3399tlr_closed : every (GhostNGram.checkLocal c3399M c3399S 2) c3399tlr.values = true := by
  decide +kernel
theorem c3399tl_closed : every (GhostNGram.checkLocal c3399M c3399S 2) c3399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762491393396) c3399tll c3399tlr (by decide +kernel) c3399tll_closed c3399tlr_closed
theorem c3399trl_closed : every (GhostNGram.checkLocal c3399M c3399S 2) c3399trl.values = true := by
  decide +kernel
theorem c3399trr_closed : every (GhostNGram.checkLocal c3399M c3399S 2) c3399trr.values = true := by
  decide +kernel
theorem c3399tr_closed : every (GhostNGram.checkLocal c3399M c3399S 2) c3399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2410818845782) c3399trl c3399trr (by decide +kernel) c3399trl_closed c3399trr_closed
theorem c3399t_closed : every (GhostNGram.checkLocal c3399M c3399S 2) c3399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762493786281) c3399tl c3399tr (by decide +kernel) c3399tl_closed c3399tr_closed
noncomputable def c3399 : VerifiedNonhalting4 := ⟨c3399M,
  GhostNGram.check_neverHalts c3399M c3399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3399t_closed)⟩
noncomputable def c3400M : Machine 4 := unpackMachine4 204236477
noncomputable def c3400tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3be45400000032810000faf4a0556d8007564dc62001d592db88007564000a77d55d15660007cd8dc54001f362db50007cd8000a001dea00000000180000a00014300001df5ea08c54001f3623188007564
noncomputable def c3400tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x77c900c00400efaca015403bed595660000b1edc540002c7adb50000b1e2aac001d8faccb00003828aac0000e0b6ab00003822aac03e76c771880f98a9b6e203e62a556d80f98a901540000e0a3150000b1e
noncomputable def c3400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411759376553) c3400tl c3400tr
noncomputable def c3400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3bea03bc0038000), (unpackWindows 12 3 5 0x55b6555adb8ee318c62ab32db56e2a8c5402a80028000), c3400t⟩
theorem c3400tl_closed : every (GhostNGram.checkLocal c3400M c3400S 2) c3400tl.values = true := by
  decide +kernel
theorem c3400tr_closed : every (GhostNGram.checkLocal c3400M c3400S 2) c3400tr.values = true := by
  decide +kernel
theorem c3400t_closed : every (GhostNGram.checkLocal c3400M c3400S 2) c3400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411759376553) c3400tl c3400tr (by decide +kernel) c3400tl_closed c3400tr_closed
noncomputable def c3400 : VerifiedNonhalting4 := ⟨c3400M,
  GhostNGram.check_neverHalts c3400M c3400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3400t_closed)⟩
noncomputable def c3401M : Machine 4 := unpackMachine4 213836477
noncomputable def c3401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13c30ccc3f303f03fc0f3000c0c3033c0c0c
noncomputable def c3401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38303c03b30ec33b0f20fcb3320f3703203cb3f2
noncomputable def c3401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3401tl c3401tr
noncomputable def c3401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3401t⟩
theorem c3401tl_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tl.values = true := by
  decide +kernel
theorem c3401tr_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tr.values = true := by
  decide +kernel
theorem c3401t_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3401tl c3401tr (by decide +kernel) c3401tl_closed c3401tr_closed
noncomputable def c3401 : VerifiedNonhalting4 := ⟨c3401M,
  GhostNGram.check_neverHalts c3401M c3401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3401t_closed)⟩
noncomputable def c3402M : Machine 4 := unpackMachine4 220236477
noncomputable def c3402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3403203c4ccc3f303f13c30ff03030cf000c00f00fc00cc
noncomputable def c3402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38303cc3b00e0c3b0cecfcb0f20fc8f3230cb33203c800e
noncomputable def c3402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3402tl c3402tr
noncomputable def c3402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3402t⟩
theorem c3402tl_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tl.values = true := by
  decide +kernel
theorem c3402tr_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tr.values = true := by
  decide +kernel
theorem c3402t_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3402tl c3402tr (by decide +kernel) c3402tl_closed c3402tr_closed
noncomputable def c3402 : VerifiedNonhalting4 := ⟨c3402M,
  GhostNGram.check_neverHalts c3402M c3402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3402t_closed)⟩
noncomputable def c3403M : Machine 4 := unpackMachine4 223436477
noncomputable def c3403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34fcc03c43f13fc0c0c00c0cf00fc0ccc
noncomputable def c3403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f3ce300c303cfcb00e03cb0f20fcb0ce
noncomputable def c3403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3403tl c3403tr
noncomputable def c3403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3403t⟩
theorem c3403tl_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403tl.values = true := by
  decide +kernel
theorem c3403tr_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403tr.values = true := by
  decide +kernel
theorem c3403t_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3403tl c3403tr (by decide +kernel) c3403tl_closed c3403tr_closed
noncomputable def c3403 : VerifiedNonhalting4 := ⟨c3403M,
  GhostNGram.check_neverHalts c3403M c3403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3403t_closed)⟩
noncomputable def c3404M : Machine 4 := unpackMachine4 229836477
noncomputable def c3404tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc00ff00ffc330f0000c330300c3c033f0
noncomputable def c3404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cdcff3000f103fc733cccc03330cc0cf303fcc
noncomputable def c3404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c3404tll c3404tlr
noncomputable def c3404trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff200fc8c3f203fc8c03230f340fcd33f34c0f2
noncomputable def c3404trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0c0f030fc0c3303303f8c3fe33ffb3303
noncomputable def c3404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c3404trl c3404trr
noncomputable def c3404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c3404tl c3404tr
noncomputable def c3404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3404t⟩
theorem c3404tll_closed : every (GhostNGram.checkLocal c3404M c3404S 2) c3404tll.values = true := by
  decide +kernel
theorem c3404tlr_closed : every (GhostNGram.checkLocal c3404M c3404S 2) c3404tlr.values = true := by
  decide +kernel
theorem c3404tl_closed : every (GhostNGram.checkLocal c3404M c3404S 2) c3404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c3404tll c3404tlr (by decide +kernel) c3404tll_closed c3404tlr_closed
theorem c3404trl_closed : every (GhostNGram.checkLocal c3404M c3404S 2) c3404trl.values = true := by
  decide +kernel
theorem c3404trr_closed : every (GhostNGram.checkLocal c3404M c3404S 2) c3404trr.values = true := by
  decide +kernel
theorem c3404tr_closed : every (GhostNGram.checkLocal c3404M c3404S 2) c3404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c3404trl c3404trr (by decide +kernel) c3404trl_closed c3404trr_closed
theorem c3404t_closed : every (GhostNGram.checkLocal c3404M c3404S 2) c3404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c3404tl c3404tr (by decide +kernel) c3404tl_closed c3404tr_closed
noncomputable def c3404 : VerifiedNonhalting4 := ⟨c3404M,
  GhostNGram.check_neverHalts c3404M c3404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3404t_closed)⟩
noncomputable def c3405M : Machine 4 := unpackMachine4 236236477
noncomputable def c3405tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf9e4a0400000ef815b5ac001ed500029df35640000000ca055568007b54ab6c001ed500001df3ca000000000600002800050c000a001dea1b6b0007b54
noncomputable def c3405tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5500eface000077c100ed6b0000a9e2aaa001daf800400ef9c2555a0002a7aadb0000a9eab6a0000e09b6a8000382b5aa0000e09b6b0000a9e
noncomputable def c3405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c3405tl c3405tr
noncomputable def c3405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3be603bc0038000), (unpackWindows 8 3 5 0xb5acdb5aadb1555555a02a80028000), c3405t⟩
theorem c3405tl_closed : every (GhostNGram.checkLocal c3405M c3405S 2) c3405tl.values = true := by
  decide +kernel
theorem c3405tr_closed : every (GhostNGram.checkLocal c3405M c3405S 2) c3405tr.values = true := by
  decide +kernel
theorem c3405t_closed : every (GhostNGram.checkLocal c3405M c3405S 2) c3405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c3405tl c3405tr (by decide +kernel) c3405tl_closed c3405tr_closed
noncomputable def c3405 : VerifiedNonhalting4 := ⟨c3405M,
  GhostNGram.check_neverHalts c3405M c3405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3405t_closed)⟩
noncomputable def c3406M : Machine 4 := unpackMachine4 245836477
noncomputable def c3406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c0cf00fc0c0c
noncomputable def c3406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f0fecff83f20f3703203cb03e
noncomputable def c3406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3406tl c3406tr
noncomputable def c3406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3406t⟩
theorem c3406tl_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tl.values = true := by
  decide +kernel
theorem c3406tr_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tr.values = true := by
  decide +kernel
theorem c3406t_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3406tl c3406tr (by decide +kernel) c3406tl_closed c3406tr_closed
noncomputable def c3406 : VerifiedNonhalting4 := ⟨c3406M,
  GhostNGram.check_neverHalts c3406M c3406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3406t_closed)⟩
noncomputable def c3407M : Machine 4 := unpackMachine4 252236477
noncomputable def c3407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34fcc03c43f13030ccc00c0cf00fc03cc
noncomputable def c3407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0fe0ffb3fe3fcb03e03c8cf20fc80fe
noncomputable def c3407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3407tl c3407tr
noncomputable def c3407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3407t⟩
theorem c3407tl_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tl.values = true := by
  decide +kernel
theorem c3407tr_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tr.values = true := by
  decide +kernel
theorem c3407t_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3407tl c3407tr (by decide +kernel) c3407tl_closed c3407tr_closed
noncomputable def c3407 : VerifiedNonhalting4 := ⟨c3407M,
  GhostNGram.check_neverHalts c3407M c3407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3407t_closed)⟩
noncomputable def c3408M : Machine 4 := unpackMachine4 255436477
noncomputable def c3408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3f300f10fc4c0c00c0cf00fc0ccc
noncomputable def c3408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c303330f0fe03c83f2c0fb3fe
noncomputable def c3408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3408tl c3408tr
noncomputable def c3408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3408t⟩
theorem c3408tl_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tl.values = true := by
  decide +kernel
theorem c3408tr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tr.values = true := by
  decide +kernel
theorem c3408t_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3408tl c3408tr (by decide +kernel) c3408tl_closed c3408tr_closed
noncomputable def c3408 : VerifiedNonhalting4 := ⟨c3408M,
  GhostNGram.check_neverHalts c3408M c3408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3408t_closed)⟩
noncomputable def c3409M : Machine 4 := unpackMachine4 2818636477
noncomputable def c3409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f10034c0c00c0c3033c0031
noncomputable def c3409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c3c0c80030c0c3c3
noncomputable def c3409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3409tl c3409tr
noncomputable def c3409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3409t⟩
theorem c3409tl_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tl.values = true := by
  decide +kernel
theorem c3409tr_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tr.values = true := by
  decide +kernel
theorem c3409t_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3409tl c3409tr (by decide +kernel) c3409tl_closed c3409tr_closed
noncomputable def c3409 : VerifiedNonhalting4 := ⟨c3409M,
  GhostNGram.check_neverHalts c3409M c3409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3409t_closed)⟩
noncomputable def c3410M : Machine 4 := unpackMachine4 5378636477
noncomputable def c3410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3c30c0c0c3003c3cdc0c8c0c00c0cf003c4003
noncomputable def c3410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3410t⟩
theorem c3410t_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410t.values = true := by
  decide +kernel
noncomputable def c3410 : VerifiedNonhalting4 := ⟨c3410M,
  GhostNGram.check_neverHalts c3410M c3410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3410t_closed)⟩
noncomputable def c3411M : Machine 4 := unpackMachine4 7938636477
noncomputable def c3411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323c300f10f34ff000c033033c0c0c
noncomputable def c3411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c3c3cb3f20c0c3c3
noncomputable def c3411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3411tl c3411tr
noncomputable def c3411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3411t⟩
theorem c3411tl_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411tl.values = true := by
  decide +kernel
theorem c3411tr_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411tr.values = true := by
  decide +kernel
theorem c3411t_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3411tl c3411tr (by decide +kernel) c3411tl_closed c3411tr_closed
noncomputable def c3411 : VerifiedNonhalting4 := ⟨c3411M,
  GhostNGram.check_neverHalts c3411M c3411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3411t_closed)⟩
noncomputable def c3412M : Machine 4 := unpackMachine4 9218636477
noncomputable def c3412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40310cc4ff000c0c3033c0c0c
noncomputable def c3412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c30f370320c0c3c3
noncomputable def c3412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3412tl c3412tr
noncomputable def c3412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3412t⟩
theorem c3412tl_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tl.values = true := by
  decide +kernel
theorem c3412tr_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tr.values = true := by
  decide +kernel
theorem c3412t_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3412tl c3412tr (by decide +kernel) c3412tl_closed c3412tr_closed
noncomputable def c3412 : VerifiedNonhalting4 := ⟨c3412M,
  GhostNGram.check_neverHalts c3412M c3412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3412t_closed)⟩
noncomputable def c3413M : Machine 4 := unpackMachine4 11778636477
noncomputable def c3413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3c30c0c0c3003c3cdc0c8c0c00c0cf003c4003
noncomputable def c3413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3413t⟩
theorem c3413t_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413t.values = true := by
  decide +kernel
noncomputable def c3413 : VerifiedNonhalting4 := ⟨c3413M,
  GhostNGram.check_neverHalts c3413M c3413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3413t_closed)⟩
noncomputable def c3414M : Machine 4 := unpackMachine4 14338636477
noncomputable def c3414t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300c80f0300f0c00f1000c030f00c03003cd
noncomputable def c3414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3414t⟩
theorem c3414t_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414t.values = true := by
  decide +kernel
noncomputable def c3414 : VerifiedNonhalting4 := ⟨c3414M,
  GhostNGram.check_neverHalts c3414M c3414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3414t_closed)⟩
noncomputable def c3415M : Machine 4 := unpackMachine4 18178636477
noncomputable def c3415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcd30300f100c0cf0f3c30f1
noncomputable def c3415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf03fc0c0c3f00c303000f003300f303
noncomputable def c3415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3415tll c3415tlr
noncomputable def c3415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff03f30ffc3f3f0ffc3f30c3c3cf0c03f
noncomputable def c3415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3cfff3f03ffcff
noncomputable def c3415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13119) c3415trl c3415trr
noncomputable def c3415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c3415tl c3415tr
noncomputable def c3415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3415t⟩
theorem c3415tll_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415tll.values = true := by
  decide +kernel
theorem c3415tlr_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415tlr.values = true := by
  decide +kernel
theorem c3415tl_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3415tll c3415tlr (by decide +kernel) c3415tll_closed c3415tlr_closed
theorem c3415trl_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415trl.values = true := by
  decide +kernel
theorem c3415trr_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415trr.values = true := by
  decide +kernel
theorem c3415tr_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13119) c3415trl c3415trr (by decide +kernel) c3415trl_closed c3415trr_closed
theorem c3415t_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c3415tl c3415tr (by decide +kernel) c3415tl_closed c3415tr_closed
noncomputable def c3415 : VerifiedNonhalting4 := ⟨c3415M,
  GhostNGram.check_neverHalts c3415M c3415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3415t_closed)⟩
noncomputable def c3416M : Machine 4 := unpackMachine4 24578636477
noncomputable def c3416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff030c3c300fc3cdc0c8c0c00c0cf003c4303
noncomputable def c3416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3416t⟩
theorem c3416t_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416t.values = true := by
  decide +kernel
noncomputable def c3416 : VerifiedNonhalting4 := ⟨c3416M,
  GhostNGram.check_neverHalts c3416M c3416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3416t_closed)⟩
noncomputable def c3417M : Machine 4 := unpackMachine4 386636477
noncomputable def c3417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8303c0cb332c3c8f0c03c4ff000c0cf030303cd
noncomputable def c3417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3417t⟩
theorem c3417t_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417t.values = true := by
  decide +kernel
noncomputable def c3417 : VerifiedNonhalting4 := ⟨c3417M,
  GhostNGram.check_neverHalts c3417M c3417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3417t_closed)⟩
noncomputable def c3418M : Machine 4 := unpackMachine4 450636477
noncomputable def c3418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f0f2cfcb03203343cdccc80313030f0c33c003030c0f303fc00f1
noncomputable def c3418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3418t⟩
theorem c3418t_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418t.values = true := by
  decide +kernel
noncomputable def c3418 : VerifiedNonhalting4 := ⟨c3418M,
  GhostNGram.check_neverHalts c3418M c3418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3418t_closed)⟩
noncomputable def c3419M : Machine 4 := unpackMachine4 517836477
noncomputable def c3419tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3276d5aa0aab55b0da0000a001daa0002c10750c000000006000004107180000a0001430aab1db0da0
noncomputable def c3419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ab356c15b0aac9db056c003356c15b000955b0db8003356d5aa0aacd5b56a8002476c36e000c9db056c
noncomputable def c3419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733531035304) c3419tll c3419tlr
noncomputable def c3419trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd820e0805536ad86501540000e08055361bcd90000838ca0400000ed8150000d86f32400036ad865
noncomputable def c3419trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb56c1cac0001db0403000156c100c19536adac20154d822c7819500edac2565403b6b0959536adac2
noncomputable def c3419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56682774) c3419trl c3419trr
noncomputable def c3419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3419tl c3419tr
noncomputable def c3419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2ada9db5ab6076c1b5680ed6c11041c0038000), (unpackWindows 5 3 5 0x1559003202a80028000), c3419t⟩
theorem c3419tll_closed : every (GhostNGram.checkLocal c3419M c3419S 2) c3419tll.values = true := by
  decide +kernel
theorem c3419tlr_closed : every (GhostNGram.checkLocal c3419M c3419S 2) c3419tlr.values = true := by
  decide +kernel
theorem c3419tl_closed : every (GhostNGram.checkLocal c3419M c3419S 2) c3419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733531035304) c3419tll c3419tlr (by decide +kernel) c3419tll_closed c3419tlr_closed
theorem c3419trl_closed : every (GhostNGram.checkLocal c3419M c3419S 2) c3419trl.values = true := by
  decide +kernel
theorem c3419trr_closed : every (GhostNGram.checkLocal c3419M c3419S 2) c3419trr.values = true := by
  decide +kernel
theorem c3419tr_closed : every (GhostNGram.checkLocal c3419M c3419S 2) c3419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56682774) c3419trl c3419trr (by decide +kernel) c3419trl_closed c3419trr_closed
theorem c3419t_closed : every (GhostNGram.checkLocal c3419M c3419S 2) c3419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3419tl c3419tr (by decide +kernel) c3419tl_closed c3419tr_closed
noncomputable def c3419 : VerifiedNonhalting4 := ⟨c3419M,
  GhostNGram.check_neverHalts c3419M c3419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3419t_closed)⟩
noncomputable def c3420M : Machine 4 := unpackMachine4 521036477
noncomputable def c3420tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55b676d6b200004b0f814000a001daa156d80edac8000a0001430002c90750c00000000600000490718000012c3c600002cb0f50c
noncomputable def c3420tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaab1db2da10000838ca0400061e3281000003b645616dd6b5ac855b6dad6b2216db6b5ac855b75ad6b200000003281
noncomputable def c3420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2297167567560) c3420tll c3420tlr
noncomputable def c3420trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382042cdad65b4aab56b596d042d5ad65b4aab1db596d042cdacb784aab56b2de1042d5acb784aab36b596d
noncomputable def c3420trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x856b2c5b000076c900c05536b2c5b01555acb16c0085658b3e0154d922c78002d6587aa01555962cf800056587c2
noncomputable def c3420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56918914) c3420trl c3420trr
noncomputable def c3420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733154586081) c3420tl c3420tr
noncomputable def c3420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5658ad6adad4edad6b26d6476ca58780ed6c91241c0038000), (unpackWindows 6 3 5 0x10b1556002002a80028000), c3420t⟩
theorem c3420tll_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420tll.values = true := by
  decide +kernel
theorem c3420tlr_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420tlr.values = true := by
  decide +kernel
theorem c3420tl_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2297167567560) c3420tll c3420tlr (by decide +kernel) c3420tll_closed c3420tlr_closed
theorem c3420trl_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420trl.values = true := by
  decide +kernel
theorem c3420trr_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420trr.values = true := by
  decide +kernel
theorem c3420tr_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56918914) c3420trl c3420trr (by decide +kernel) c3420trl_closed c3420trr_closed
theorem c3420t_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733154586081) c3420tl c3420tr (by decide +kernel) c3420tl_closed c3420tr_closed
noncomputable def c3420 : VerifiedNonhalting4 := ⟨c3420M,
  GhostNGram.check_neverHalts c3420M c3420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3420t_closed)⟩
noncomputable def c3421M : Machine 4 := unpackMachine4 524236477
noncomputable def c3421tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23151df5cd8dc5477d73615660007cd8dc54001f362db50007cd82c5477d736000280077a82c54001f360002800050c000000006000004907180000b241d4323150007cd8
noncomputable def c3421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef915016203e62a40000003281dc6277d5590058be5d5640000838ca0556d80075642c6277d559371880075642c62001d5923188007564b6e2001d5923189df5564
noncomputable def c3421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22882409688) c3421tll c3421tlr
noncomputable def c3421trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5500003828aac0000e08002cbb98a9dc62fae62a6db8beb98a98aac03e76c4058beb98a92c62fae62a6db880f98a98c6203e62a771880f98a955b603e62a6318beb98a9
noncomputable def c3421trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb151df2b76000077c900e2ab00efaca2aac77cba8a2ab000763e8c5403bed5adb50000b1e55980002c7a3150000b1eb32c0000e080003e48382dc540002c780553e48b1e
noncomputable def c3421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3756754207618) c3421trl c3421trr
noncomputable def c3421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762491934889) c3421tl c3421tr
noncomputable def c3421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x7cba77d4ef900ef7c91241c0038000), (unpackWindows 15 3 5 0xab6e2ab5b71dc6318c4b1880b155996dab715462a2c5402a80028000), c3421t⟩
theorem c3421tll_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tll.values = true := by
  decide +kernel
theorem c3421tlr_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tlr.values = true := by
  decide +kernel
theorem c3421tl_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22882409688) c3421tll c3421tlr (by decide +kernel) c3421tll_closed c3421tlr_closed
theorem c3421trl_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421trl.values = true := by
  decide +kernel
theorem c3421trr_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421trr.values = true := by
  decide +kernel
theorem c3421tr_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3756754207618) c3421trl c3421trr (by decide +kernel) c3421trl_closed c3421trr_closed
theorem c3421t_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762491934889) c3421tl c3421tr (by decide +kernel) c3421tl_closed c3421tr_closed
noncomputable def c3421 : VerifiedNonhalting4 := ⟨c3421M,
  GhostNGram.check_neverHalts c3421M c3421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3421t_closed)⟩
noncomputable def c3422M : Machine 4 := unpackMachine4 527436477
noncomputable def c3422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f100f3430cc0f33000f10f3c0300c000c000f00c3c03c0c
noncomputable def c3422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c0f0f0003c300c0f0330038cc0e030c8cc3233cc8cf0e
noncomputable def c3422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3422tl c3422tr
noncomputable def c3422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c3422t⟩
theorem c3422tl_closed : every (GhostNGram.checkLocal c3422M c3422S 2) c3422tl.values = true := by
  decide +kernel
theorem c3422tr_closed : every (GhostNGram.checkLocal c3422M c3422S 2) c3422tr.values = true := by
  decide +kernel
theorem c3422t_closed : every (GhostNGram.checkLocal c3422M c3422S 2) c3422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3422tl c3422tr (by decide +kernel) c3422tl_closed c3422tr_closed
noncomputable def c3422 : VerifiedNonhalting4 := ⟨c3422M,
  GhostNGram.check_neverHalts c3422M c3422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3422t_closed)⟩
noncomputable def c3423M : Machine 4 := unpackMachine4 533836477
noncomputable def c3423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13c30ccc3f30cf03fc0f3000c0c3003c0c0c
noncomputable def c3423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce0c0f00ecc3b0cecccb0f20f34032c0cb3f2
noncomputable def c3423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3423tl c3423tr
noncomputable def c3423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3423t⟩
theorem c3423tl_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tl.values = true := by
  decide +kernel
theorem c3423tr_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tr.values = true := by
  decide +kernel
theorem c3423t_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3423tl c3423tr (by decide +kernel) c3423tl_closed c3423tr_closed
noncomputable def c3423 : VerifiedNonhalting4 := ⟨c3423M,
  GhostNGram.check_neverHalts c3423M c3423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3423t_closed)⟩
noncomputable def c3424M : Machine 4 := unpackMachine4 540236477
noncomputable def c3424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd00c80f13330fcc0fc4c0c3c30cf000c00f03fc00cc
noncomputable def c3424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf383030c3b30ec33b3f20038f3230cb332c3cb00e
noncomputable def c3424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3424tl c3424tr
noncomputable def c3424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3424t⟩
theorem c3424tl_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tl.values = true := by
  decide +kernel
theorem c3424tr_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tr.values = true := by
  decide +kernel
theorem c3424t_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3424tl c3424tr (by decide +kernel) c3424tl_closed c3424tr_closed
noncomputable def c3424 : VerifiedNonhalting4 := ⟨c3424M,
  GhostNGram.check_neverHalts c3424M c3424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3424t_closed)⟩
noncomputable def c3425M : Machine 4 := unpackMachine4 543436477
noncomputable def c3425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf340323f300f10fc4c0c3c30cf000c00f03fc0ccc
noncomputable def c3425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03cf38003300f00ecc3b3f2cccb0f2003b0ce
noncomputable def c3425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3425tl c3425tr
noncomputable def c3425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3425t⟩
theorem c3425tl_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tl.values = true := by
  decide +kernel
theorem c3425tr_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tr.values = true := by
  decide +kernel
theorem c3425t_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3425tl c3425tr (by decide +kernel) c3425tl_closed c3425tr_closed
noncomputable def c3425 : VerifiedNonhalting4 := ⟨c3425M,
  GhostNGram.check_neverHalts c3425M c3425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3425t_closed)⟩
noncomputable def c3426M : Machine 4 := unpackMachine4 549836477
noncomputable def c3426tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c33f30003c030f00ccc33330000c33030cf0c03f30
noncomputable def c3426tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c3303ccc003c4300ccf3c333f0cffc03c0c
noncomputable def c3426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c3426tll c3426tlr
noncomputable def c3426trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332300c80c32330c8c3cd03334cccd00f34cfcd
noncomputable def c3426trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0300c0c330303c0cc33e300f80c3e330f8cf3e
noncomputable def c3426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c3426trl c3426trr
noncomputable def c3426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3426tl c3426tr
noncomputable def c3426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3426t⟩
theorem c3426tll_closed : every (GhostNGram.checkLocal c3426M c3426S 2) c3426tll.values = true := by
  decide +kernel
theorem c3426tlr_closed : every (GhostNGram.checkLocal c3426M c3426S 2) c3426tlr.values = true := by
  decide +kernel
theorem c3426tl_closed : every (GhostNGram.checkLocal c3426M c3426S 2) c3426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c3426tll c3426tlr (by decide +kernel) c3426tll_closed c3426tlr_closed
theorem c3426trl_closed : every (GhostNGram.checkLocal c3426M c3426S 2) c3426trl.values = true := by
  decide +kernel
theorem c3426trr_closed : every (GhostNGram.checkLocal c3426M c3426S 2) c3426trr.values = true := by
  decide +kernel
theorem c3426tr_closed : every (GhostNGram.checkLocal c3426M c3426S 2) c3426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c3426trl c3426trr (by decide +kernel) c3426trl_closed c3426trr_closed
theorem c3426t_closed : every (GhostNGram.checkLocal c3426M c3426S 2) c3426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3426tl c3426tr (by decide +kernel) c3426tl_closed c3426tr_closed
noncomputable def c3426 : VerifiedNonhalting4 := ⟨c3426M,
  GhostNGram.check_neverHalts c3426M c3426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3426t_closed)⟩
noncomputable def c3427M : Machine 4 := unpackMachine4 556236477
noncomputable def c3427tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xef8150000000ca0400020e32812aac77ced51b6b0007b54b5ac001ed500553e19b54ab6c001ed5000280077a8b55a001ed50002800050c000000006000004107180000b041d43156b0007b54
noncomputable def c3427tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1df040355ac03beb38aab1df0ae6b5aa001daf80553e08a9e2aaa77c328956a80ef9c26dac0002a7ad568000a9eab6c0002a7ad6a8000382ab6a0000e09b6a80003820000f820e0ad6b0000a9e
noncomputable def c3427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c3427tl c3427tr
noncomputable def c3427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xef800ef7c11041c0038000), (unpackWindows 10 3 5 0x2d6b36d655ad56d8aab5ad5b55a02a80028000), c3427t⟩
theorem c3427tl_closed : every (GhostNGram.checkLocal c3427M c3427S 2) c3427tl.values = true := by
  decide +kernel
theorem c3427tr_closed : every (GhostNGram.checkLocal c3427M c3427S 2) c3427tr.values = true := by
  decide +kernel
theorem c3427t_closed : every (GhostNGram.checkLocal c3427M c3427S 2) c3427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c3427tl c3427tr (by decide +kernel) c3427tl_closed c3427tr_closed
noncomputable def c3427 : VerifiedNonhalting4 := ⟨c3427M,
  GhostNGram.check_neverHalts c3427M c3427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3427t_closed)⟩
noncomputable def c3428M : Machine 4 := unpackMachine4 559436477
noncomputable def c3428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f100f3430cc0f33000f10f3c0300c000c000f00c3c03c0c
noncomputable def c3428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03ccf0f3003cf00c0f03300f8cc3e030c8cc3233cc8cf3e
noncomputable def c3428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3428tl c3428tr
noncomputable def c3428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c3428t⟩
theorem c3428tl_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428tl.values = true := by
  decide +kernel
theorem c3428tr_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428tr.values = true := by
  decide +kernel
theorem c3428t_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3428tl c3428tr (by decide +kernel) c3428tl_closed c3428tr_closed
noncomputable def c3428 : VerifiedNonhalting4 := ⟨c3428M,
  GhostNGram.check_neverHalts c3428M c3428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3428t_closed)⟩
noncomputable def c3429M : Machine 4 := unpackMachine4 565836477
noncomputable def c3429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ccc3f300f13fc0c0c00c00f033c0f0c
noncomputable def c3429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f33ec3fb3fec3cb3f200cb032cccb03e
noncomputable def c3429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3429tl c3429tr
noncomputable def c3429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3429t⟩
theorem c3429tl_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429tl.values = true := by
  decide +kernel
theorem c3429tr_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429tr.values = true := by
  decide +kernel
theorem c3429t_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3429tl c3429tr (by decide +kernel) c3429tl_closed c3429tr_closed
noncomputable def c3429 : VerifiedNonhalting4 := ⟨c3429M,
  GhostNGram.check_neverHalts c3429M c3429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3429t_closed)⟩
noncomputable def c3430M : Machine 4 := unpackMachine4 572236477
noncomputable def c3430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3403203c43cc3f303f13c30ff03030cf000c00f00fc0ccc
noncomputable def c3430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0c0f0feccf80fe0ffb3f23fc8cf2cccb0f20fcb03e
noncomputable def c3430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3430tl c3430tr
noncomputable def c3430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3430t⟩
theorem c3430tl_closed : every (GhostNGram.checkLocal c3430M c3430S 1) c3430tl.values = true := by
  decide +kernel
theorem c3430tr_closed : every (GhostNGram.checkLocal c3430M c3430S 1) c3430tr.values = true := by
  decide +kernel
theorem c3430t_closed : every (GhostNGram.checkLocal c3430M c3430S 1) c3430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3430tl c3430tr (by decide +kernel) c3430tl_closed c3430tr_closed
noncomputable def c3430 : VerifiedNonhalting4 := ⟨c3430M,
  GhostNGram.check_neverHalts c3430M c3430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3430t_closed)⟩
noncomputable def c3431M : Machine 4 := unpackMachine4 575436477
noncomputable def c3431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c83f13f300f10f34c0c3c30cf000c00f03fc0ccc
noncomputable def c3431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3cff8303030c33eccfb3f2cccb0f2c0fb0fe
noncomputable def c3431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3431tl c3431tr
noncomputable def c3431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3431t⟩
theorem c3431tl_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431tl.values = true := by
  decide +kernel
theorem c3431tr_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431tr.values = true := by
  decide +kernel
theorem c3431t_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3431tl c3431tr (by decide +kernel) c3431tl_closed c3431tr_closed
noncomputable def c3431 : VerifiedNonhalting4 := ⟨c3431M,
  GhostNGram.check_neverHalts c3431M c3431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3431t_closed)⟩
noncomputable def c3432M : Machine 4 := unpackMachine4 578636477
noncomputable def c3432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0f0f2c0cb332cfc8f0c03c4ff000c0cf030303cd
noncomputable def c3432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3432t⟩
theorem c3432t_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432t.values = true := by
  decide +kernel
noncomputable def c3432 : VerifiedNonhalting4 := ⟨c3432M,
  GhostNGram.check_neverHalts c3432M c3432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3432t_closed)⟩
noncomputable def c3433M : Machine 4 := unpackMachine4 706636477
noncomputable def c3433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3cdc0c8c0c00c0cf03fc00f1
noncomputable def c3433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3433t⟩
theorem c3433t_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433t.values = true := by
  decide +kernel
noncomputable def c3433 : VerifiedNonhalting4 := ⟨c3433M,
  GhostNGram.check_neverHalts c3433M c3433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3433t_closed)⟩
noncomputable def c3434M : Machine 4 := unpackMachine4 773836477
noncomputable def c3434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1cc030f0ccfc33330f0000c300300c3c0300c
noncomputable def c3434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff33f00380f333fccfc3cd0cfc7f3f100f34c032
noncomputable def c3434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c3434tl c3434tr
noncomputable def c3434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3434t⟩
theorem c3434tl_closed : every (GhostNGram.checkLocal c3434M c3434S 2) c3434tl.values = true := by
  decide +kernel
theorem c3434tr_closed : every (GhostNGram.checkLocal c3434M c3434S 2) c3434tr.values = true := by
  decide +kernel
theorem c3434t_closed : every (GhostNGram.checkLocal c3434M c3434S 2) c3434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c3434tl c3434tr (by decide +kernel) c3434tl_closed c3434tr_closed
noncomputable def c3434 : VerifiedNonhalting4 := ⟨c3434M,
  GhostNGram.check_neverHalts c3434M c3434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3434t_closed)⟩
noncomputable def c3435M : Machine 4 := unpackMachine4 780236477
noncomputable def c3435t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33300cbc00e00f34f3f1fcfc70032003c4f0ccfc33030f0000c3c0f00c03033f1
noncomputable def c3435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3435t⟩
theorem c3435t_closed : every (GhostNGram.checkLocal c3435M c3435S 2) c3435t.values = true := by
  decide +kernel
noncomputable def c3435 : VerifiedNonhalting4 := ⟨c3435M,
  GhostNGram.check_neverHalts c3435M c3435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3435t_closed)⟩
noncomputable def c3436M : Machine 4 := unpackMachine4 796236477
noncomputable def c3436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c330f0cc003c4300c000c000f00c3c000cc
noncomputable def c3436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300038c00ef0038303200f340032300c8f032
noncomputable def c3436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3436tl c3436tr
noncomputable def c3436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3436t⟩
theorem c3436tl_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436tl.values = true := by
  decide +kernel
theorem c3436tr_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436tr.values = true := by
  decide +kernel
theorem c3436t_closed : every (GhostNGram.checkLocal c3436M c3436S 2) c3436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3436tl c3436tr (by decide +kernel) c3436tl_closed c3436tr_closed
noncomputable def c3436 : VerifiedNonhalting4 := ⟨c3436M,
  GhostNGram.check_neverHalts c3436M c3436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3436t_closed)⟩
noncomputable def c3437M : Machine 4 := unpackMachine4 812236477
noncomputable def c3437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc7f3f1c03c7f0cc003c433f1f033000ccc033330f0000c030f00c030f0cc
noncomputable def c3437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33ffccf0f33f00f80f33f3ccf3032000f8c032c0f37c3cd0c0cb003e
noncomputable def c3437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c3437tl c3437tr
noncomputable def c3437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3437t⟩
theorem c3437tl_closed : every (GhostNGram.checkLocal c3437M c3437S 2) c3437tl.values = true := by
  decide +kernel
theorem c3437tr_closed : every (GhostNGram.checkLocal c3437M c3437S 2) c3437tr.values = true := by
  decide +kernel
theorem c3437t_closed : every (GhostNGram.checkLocal c3437M c3437S 2) c3437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c3437tl c3437tr (by decide +kernel) c3437tl_closed c3437tr_closed
noncomputable def c3437 : VerifiedNonhalting4 := ⟨c3437M,
  GhostNGram.check_neverHalts c3437M c3437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3437t_closed)⟩
noncomputable def c3438M : Machine 4 := unpackMachine4 828236477
noncomputable def c3438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c83ff100f3433f13ff3000f103fc40fcc0cf30f3cc0c03000300c3c00ff03c3303fcc
noncomputable def c3438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3333ffbcffef0ff803fe30ff80ffe303f8fff2f00f80ff20cfc8f3f20ffcbc0fe
noncomputable def c3438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c3438tl c3438tr
noncomputable def c3438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3438t⟩
theorem c3438tl_closed : every (GhostNGram.checkLocal c3438M c3438S 2) c3438tl.values = true := by
  decide +kernel
theorem c3438tr_closed : every (GhostNGram.checkLocal c3438M c3438S 2) c3438tr.values = true := by
  decide +kernel
theorem c3438t_closed : every (GhostNGram.checkLocal c3438M c3438S 2) c3438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c3438tl c3438tr (by decide +kernel) c3438tl_closed c3438tr_closed
noncomputable def c3438 : VerifiedNonhalting4 := ⟨c3438M,
  GhostNGram.check_neverHalts c3438M c3438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3438t_closed)⟩
noncomputable def c3439M : Machine 4 := unpackMachine4 837836477
noncomputable def c3439t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf380f33300c833f2000380fcc003c4300c000c030f00033003cd
noncomputable def c3439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3439t⟩
theorem c3439t_closed : every (GhostNGram.checkLocal c3439M c3439S 2) c3439t.values = true := by
  decide +kernel
noncomputable def c3439 : VerifiedNonhalting4 := ⟨c3439M,
  GhostNGram.check_neverHalts c3439M c3439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3439t_closed)⟩
noncomputable def c3440M : Machine 4 := unpackMachine4 841036477
noncomputable def c3440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403103c400d30300cc00c0c3033c03cc
noncomputable def c3440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303383ce00ccff2c0c8c3233c800e
noncomputable def c3440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3440tl c3440tr
noncomputable def c3440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3440t⟩
theorem c3440tl_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440tl.values = true := by
  decide +kernel
theorem c3440tr_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440tr.values = true := by
  decide +kernel
theorem c3440t_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3440tl c3440tr (by decide +kernel) c3440tl_closed c3440tr_closed
noncomputable def c3440 : VerifiedNonhalting4 := ⟨c3440M,
  GhostNGram.check_neverHalts c3440M c3440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3440t_closed)⟩
noncomputable def c3441M : Machine 4 := unpackMachine4 844236477
noncomputable def c3441tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f10cfc40fcc3c333f0cc003c430f00c030c0f0000c000f0f03c030cc
noncomputable def c3441tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf380f333003bc00e00338c0320cfc80032fcfc403cdc00c8000e
noncomputable def c3441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c3441tl c3441tr
noncomputable def c3441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3441t⟩
theorem c3441tl_closed : every (GhostNGram.checkLocal c3441M c3441S 2) c3441tl.values = true := by
  decide +kernel
theorem c3441tr_closed : every (GhostNGram.checkLocal c3441M c3441S 2) c3441tr.values = true := by
  decide +kernel
theorem c3441t_closed : every (GhostNGram.checkLocal c3441M c3441S 2) c3441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c3441tl c3441tr (by decide +kernel) c3441tl_closed c3441tr_closed
noncomputable def c3441 : VerifiedNonhalting4 := ⟨c3441M,
  GhostNGram.check_neverHalts c3441M c3441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3441t_closed)⟩
noncomputable def c3442M : Machine 4 := unpackMachine4 853836477
noncomputable def c3442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3c303cc03c4ff000c033033c0c0c
noncomputable def c3442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0ce0f3b3f2cccb0f233c8ff2
noncomputable def c3442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3442tl c3442tr
noncomputable def c3442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3442t⟩
theorem c3442tl_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442tl.values = true := by
  decide +kernel
theorem c3442tr_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442tr.values = true := by
  decide +kernel
theorem c3442t_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3442tl c3442tr (by decide +kernel) c3442tl_closed c3442tr_closed
noncomputable def c3442 : VerifiedNonhalting4 := ⟨c3442M,
  GhostNGram.check_neverHalts c3442M c3442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3442t_closed)⟩
noncomputable def c3443M : Machine 4 := unpackMachine4 857036477
noncomputable def c3443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383333fcb03233c80ce03c43cc0cc4ff000c0cf030303cd
noncomputable def c3443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3443t⟩
theorem c3443t_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443t.values = true := by
  decide +kernel
noncomputable def c3443 : VerifiedNonhalting4 := ⟨c3443M,
  GhostNGram.check_neverHalts c3443M c3443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3443t_closed)⟩
noncomputable def c3444M : Machine 4 := unpackMachine4 860236477
noncomputable def c3444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8032c0c83f13f300f10f34ccc3c300cc3fc003003c0cf030303cc
noncomputable def c3444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f3b3ce033830ecc3b0ce003b3f23fcb0f2ccc8f3233cb00e
noncomputable def c3444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3444tl c3444tr
noncomputable def c3444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3444t⟩
theorem c3444tl_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444tl.values = true := by
  decide +kernel
theorem c3444tr_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444tr.values = true := by
  decide +kernel
theorem c3444t_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3444tl c3444tr (by decide +kernel) c3444tl_closed c3444tr_closed
noncomputable def c3444 : VerifiedNonhalting4 := ⟨c3444M,
  GhostNGram.check_neverHalts c3444M c3444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3444t_closed)⟩
noncomputable def c3445M : Machine 4 := unpackMachine4 863436477
noncomputable def c3445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3833333c8ff203380f10f34c0c00c0cf00f33032
noncomputable def c3445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3445t⟩
theorem c3445t_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445t.values = true := by
  decide +kernel
noncomputable def c3445 : VerifiedNonhalting4 := ⟨c3445M,
  GhostNGram.check_neverHalts c3445M c3445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3445t_closed)⟩
noncomputable def c3446M : Machine 4 := unpackMachine4 869836477
noncomputable def c3446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f370f13f300f10334ccc0f30cf000c0c3030333cc
noncomputable def c3446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333ccf3fec3f83fe0ccfff2c0fbcf2c0c8cf23fc80fe
noncomputable def c3446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3446tl c3446tr
noncomputable def c3446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3446t⟩
theorem c3446tl_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446tl.values = true := by
  decide +kernel
theorem c3446tr_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446tr.values = true := by
  decide +kernel
theorem c3446t_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3446tl c3446tr (by decide +kernel) c3446tl_closed c3446tr_closed
noncomputable def c3446 : VerifiedNonhalting4 := ⟨c3446M,
  GhostNGram.check_neverHalts c3446M c3446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3446t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
