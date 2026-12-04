import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c2281M : Machine 4 := unpackMachine4 15374703467
noncomputable def c2281tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ffc3fff0f3fcfcff03ffccc0f033fc00003f0000c0f333fc
noncomputable def c2281tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff133fc4f3f1fcfc40ff1cc0c433f1000c700310c0c733f1
noncomputable def c2281tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2281tlll c2281tllr
noncomputable def c2281tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f7f03d303f7c0fdfffc7303d0ffc73ff13ffc4f03d
noncomputable def c2281tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffdc3ff733fd3cff7f3fd30ff7c3fdfc3f403fdc0ff433fd
noncomputable def c2281tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2281tlrl c2281tlrr
noncomputable def c2281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2281tll c2281tlr
noncomputable def c2281trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f203fc800f2c03c8c0f23fff7fffdf3ff43ffdcfff4f032
noncomputable def c2281trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ce3c33800cec0338c0cecffc8fff233fcbcff20ffcbfff2
noncomputable def c2281trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c2281trll c2281trlr
noncomputable def c2281trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffce000fc3fcecff38ffcec3f38cfce3cf3bf3ce03f3bcfce
noncomputable def c2281trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffc0fffc3ffccfffc0ffcc3fff00ffc0ff00fffc3ff
noncomputable def c2281trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c2281trrl c2281trrr
noncomputable def c2281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c2281trl c2281trr
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2281t⟩
theorem c2281tlll_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tlll.values = true := by
  decide +kernel
theorem c2281tllr_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tllr.values = true := by
  decide +kernel
theorem c2281tll_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2281tlll c2281tllr (by decide +kernel) c2281tlll_closed c2281tllr_closed
theorem c2281tlrl_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tlrl.values = true := by
  decide +kernel
theorem c2281tlrr_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tlrr.values = true := by
  decide +kernel
theorem c2281tlr_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2281tlrl c2281tlrr (by decide +kernel) c2281tlrl_closed c2281tlrr_closed
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2281tll c2281tlr (by decide +kernel) c2281tll_closed c2281tlr_closed
theorem c2281trll_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281trll.values = true := by
  decide +kernel
theorem c2281trlr_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281trlr.values = true := by
  decide +kernel
theorem c2281trl_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c2281trll c2281trlr (by decide +kernel) c2281trll_closed c2281trlr_closed
theorem c2281trrl_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281trrl.values = true := by
  decide +kernel
theorem c2281trrr_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281trrr.values = true := by
  decide +kernel
theorem c2281trr_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c2281trrl c2281trrr (by decide +kernel) c2281trrl_closed c2281trrr_closed
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c2281trl c2281trr (by decide +kernel) c2281trl_closed c2281trr_closed
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 20494703467
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f4333d0fcf40ff1000c403f13c0f433fc3ff00303c3f3000000fc000f0c03cf003ffc
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff33ffc3fff3cffc03ff0cffc0ff3cf38f0ce3f33800f200ff4f03203fc8ffce
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 21774703467
noncomputable def c2283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c830fd00ff4fff103fc43ff13c0f433f1000c4f0f10cff00000fc000303c0fff0f3f1
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ffc0fff33ffcc3fff03fc03fff0fffc03f0ff38ffce3cf380ff23c33833ce03f38c0ff
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2283t⟩
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 2) c2283tl.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 2) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 2) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 2590703467
noncomputable def c2284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff3c3c0003c0030f0cfc
noncomputable def c2284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f73f1c0c70f10fc4c3d
noncomputable def c2284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2284tll c2284tlr
noncomputable def c2284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cbc320ff4ffdfff40f2
noncomputable def c2284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f3c3ffceffcbc0ef338c0f
noncomputable def c2284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2284trl c2284trr
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2284t⟩
theorem c2284tll_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tll.values = true := by
  decide +kernel
theorem c2284tlr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tlr.values = true := by
  decide +kernel
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2284tll c2284tlr (by decide +kernel) c2284tll_closed c2284tlr_closed
theorem c2284trl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284trl.values = true := by
  decide +kernel
theorem c2284trr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284trr.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2284trl c2284trr (by decide +kernel) c2284trl_closed c2284trr_closed
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 7710703467
noncomputable def c2285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf303fc00003c00fc0003c
noncomputable def c2285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7c3d3cf7f3d00c43f1f3f0ffcfff0c3d
noncomputable def c2285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2285tll c2285tlr
noncomputable def c2285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32fcc80f2fff4c32f3f43fd3ff7c32
noncomputable def c2285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3fcceffcbc0efc3bfce
noncomputable def c2285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2285trl c2285trr
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2285t⟩
theorem c2285tll_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tll.values = true := by
  decide +kernel
theorem c2285tlr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tlr.values = true := by
  decide +kernel
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2285tll c2285tlr (by decide +kernel) c2285tll_closed c2285tlr_closed
theorem c2285trl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285trl.values = true := by
  decide +kernel
theorem c2285trr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285trr.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2285trl c2285trr (by decide +kernel) c2285trl_closed c2285trr_closed
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 8990703467
noncomputable def c2286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf303fc00003c00fc00c3c
noncomputable def c2286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00f4c3df0f40f13ff3ffc00c43f1
noncomputable def c2286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2286tll c2286tlr
noncomputable def c2286trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbc32fcc80f20ff4ffd03f4cfdf3f7ffd
noncomputable def c2286trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3fcceffcbc0efc3bfce
noncomputable def c2286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2286trl c2286trr
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2286t⟩
theorem c2286tll_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tll.values = true := by
  decide +kernel
theorem c2286tlr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tlr.values = true := by
  decide +kernel
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2286tll c2286tlr (by decide +kernel) c2286tll_closed c2286tlr_closed
theorem c2286trl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286trl.values = true := by
  decide +kernel
theorem c2286trr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286trr.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2286trl c2286trr (by decide +kernel) c2286trl_closed c2286trr_closed
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 14110703467
noncomputable def c2287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cc00003c00fc03fc0
noncomputable def c2287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf4031f3f0ffcfff03f1
noncomputable def c2287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2287tll c2287tlr
noncomputable def c2287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3203c8ffd33f7cfd0ff7ffd
noncomputable def c2287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cffcceffcbc0efc3bfce
noncomputable def c2287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2287trl c2287trr
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2287t⟩
theorem c2287tll_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tll.values = true := by
  decide +kernel
theorem c2287tlr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tlr.values = true := by
  decide +kernel
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2287tll c2287tlr (by decide +kernel) c2287tll_closed c2287tlr_closed
theorem c2287trl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287trl.values = true := by
  decide +kernel
theorem c2287trr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287trr.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2287trl c2287trr (by decide +kernel) c2287trl_closed c2287trr_closed
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 16670703467
noncomputable def c2288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd03f4cfd30f40310fc7c3d3ff0cfcf3f0c3c0003c00f0f3ffc
noncomputable def c2288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30ffcceff3bc3fffcbcf20fcbc323ff7ffd03cbc0e
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2288t⟩
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tl.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tr.values = true := by
  decide +kernel
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 20510703467
noncomputable def c2289tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c0303cc00003c00fc03fc0
noncomputable def c2289tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4c3df0f4f3d00c4331f3f0ffcfff03f1
noncomputable def c2289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2289tll c2289tlr
noncomputable def c2289trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2ffcbf3203cbcf23ff7ffd33f7cfd0ff7c32
noncomputable def c2289trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3ff33bfcef038f0efc3803f
noncomputable def c2289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2289trl c2289trr
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2289t⟩
theorem c2289tll_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tll.values = true := by
  decide +kernel
theorem c2289tlr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tlr.values = true := by
  decide +kernel
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2289tll c2289tlr (by decide +kernel) c2289tll_closed c2289tlr_closed
theorem c2289trl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289trl.values = true := by
  decide +kernel
theorem c2289trr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289trr.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2289trl c2289trr (by decide +kernel) c2289trl_closed c2289trr_closed
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 21790703467
noncomputable def c2290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cc00003c00fc03fc0
noncomputable def c2290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf4031f3f0ffcfff03f1
noncomputable def c2290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2290tll c2290tlr
noncomputable def c2290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3203c8ffd33f7cfd0ff7ffd
noncomputable def c2290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cffcceffcbc0efc3bfce
noncomputable def c2290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2290trl c2290trr
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2290t⟩
theorem c2290tll_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tll.values = true := by
  decide +kernel
theorem c2290tlr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tlr.values = true := by
  decide +kernel
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2290tll c2290tlr (by decide +kernel) c2290tll_closed c2290tlr_closed
theorem c2290trl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290trl.values = true := by
  decide +kernel
theorem c2290trr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290trr.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2290trl c2290trr (by decide +kernel) c2290trl_closed c2290trr_closed
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 2606703467
noncomputable def c2291tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f103fc7f0f1f00c4f0f13cfc433fc0fff0303c00003f000fc0f00031
noncomputable def c2291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff4f3fdfc3f403fdf0ff7c0fd0c3f4f03dfffc7c03dfc0f4f0fd
noncomputable def c2291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2291tll c2291tlr
noncomputable def c2291trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc8f0fe003c8f0f2fc3cbfffd3c0c83ffd03ff7cffd3fff7f032
noncomputable def c2291trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcffc33cf3cffcf3ffffefc03c3ffe3cffbf3fe3fff8f0cf
noncomputable def c2291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2291trl c2291trr
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2291t⟩
theorem c2291tll_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tll.values = true := by
  decide +kernel
theorem c2291tlr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tlr.values = true := by
  decide +kernel
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2291tll c2291tlr (by decide +kernel) c2291tll_closed c2291tlr_closed
theorem c2291trl_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291trl.values = true := by
  decide +kernel
theorem c2291trr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291trr.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2291trl c2291trr (by decide +kernel) c2291trl_closed c2291trr_closed
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 7726703467
noncomputable def c2292tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xcbef9aad757ac00007155756943b6f9aad757ac0000700002694000000000010001da900000100be5e90000010000007aad75694
noncomputable def c2292tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3b6f9000027d46df2f00ab2bc47df2f00ab2bc47df2f5d572bc4cbef9155757ac000ed5d572bc46df2f5d572bc4000ed00ab2bc4
noncomputable def c2292tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1045605851289516) c2292tlll c2292tllr
noncomputable def c2292tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3b6f9000555bd3b6f9aaeab5bdcbef9aaeab5bd3b6f95aeab5bd00007aaeab5b500007000555b5cbef95aeab5bd7df2f00002aa5000ed00002aa56df2f00002aa5000005d56ba9d000000000228100000aad7528100000155752810000000aaba9d000075aeab5b5
noncomputable def c2292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3587676376672212) c2292tll c2292tlr
noncomputable def c2292trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xbe5f75d56bae57df2f155755dd01db75d56bae5000ed155755dd000edaad755dd6df2faad755dd7df2faad755dd6df2f155755dd
noncomputable def c2292trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1db75aeabcca6df2f0000048a7df2f0000048a00000aaea5382be5f700aabae50000000045382000005aea5382000ed0000048a
noncomputable def c2292trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32671827409637) c2292trll c2292trlr
noncomputable def c2292trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xbe5f10005592fbe5f1aaeab92f01db10005592fbe5f15aeab92f7df2f00aab8d601db15aeab92f01db1aaeab92f000ed00aab8d66df2f5d56b8d67df2f5d56b8d6be5f700055cca01db7aaeabccabe5f7aaeabcca01db700055cca000ed5d56b8d66df2f00aab8d6
noncomputable def c2292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3349075288833226) c2292trl c2292trr
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3587676377011645) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x15575aad7500055aaeab5aeab00aab5d56b0000200000), (unpackWindows 9 4 5 0xcbef93b6f9be5f701db77df2f6df2f000ed0000700000), c2292t⟩
theorem c2292tlll_closed : every (GhostNGram.checkLocal c2292M c2292S 3) c2292tlll.values = true := by
  decide +kernel
theorem c2292tllr_closed : every (GhostNGram.checkLocal c2292M c2292S 3) c2292tllr.values = true := by
  decide +kernel
theorem c2292tll_closed : every (GhostNGram.checkLocal c2292M c2292S 3) c2292tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1045605851289516) c2292tlll c2292tllr (by decide +kernel) c2292tlll_closed c2292tllr_closed
theorem c2292tlr_closed : every (GhostNGram.checkLocal c2292M c2292S 3) c2292tlr.values = true := by
  decide +kernel
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 3) c2292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3587676376672212) c2292tll c2292tlr (by decide +kernel) c2292tll_closed c2292tlr_closed
theorem c2292trll_closed : every (GhostNGram.checkLocal c2292M c2292S 3) c2292trll.values = true := by
  decide +kernel
theorem c2292trlr_closed : every (GhostNGram.checkLocal c2292M c2292S 3) c2292trlr.values = true := by
  decide +kernel
theorem c2292trl_closed : every (GhostNGram.checkLocal c2292M c2292S 3) c2292trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32671827409637) c2292trll c2292trlr (by decide +kernel) c2292trll_closed c2292trlr_closed
theorem c2292trr_closed : every (GhostNGram.checkLocal c2292M c2292S 3) c2292trr.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 3) c2292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3349075288833226) c2292trl c2292trr (by decide +kernel) c2292trl_closed c2292trr_closed
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 3) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3587676377011645) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 9006703467
noncomputable def c2293tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3fcc0fcf03ffc0fcc03ff0000003f000ff003f0c0
noncomputable def c2293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd3f0f4f33d3fcf40ff10cff03ffc000c4f03d
noncomputable def c2293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c2293tll c2293tlr
noncomputable def c2293trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfe003c80ff23c3f8f33200ff4f0323f0c8ff32
noncomputable def c2293trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcffc33ffccffcf3ff30f3fffbf00fff03fff0f
noncomputable def c2293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c2293trl c2293trr
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2293t⟩
theorem c2293tll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tll.values = true := by
  decide +kernel
theorem c2293tlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlr.values = true := by
  decide +kernel
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c2293tll c2293tlr (by decide +kernel) c2293tll_closed c2293tlr_closed
theorem c2293trl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trl.values = true := by
  decide +kernel
theorem c2293trr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trr.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c2293trl c2293trr (by decide +kernel) c2293trl_closed c2293trr_closed
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 14126703467
noncomputable def c2294tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f19d5797dc6c6775e5f71b1980027d47c660009f51b19d5797dc000e0009a50003d57569400000000400ed480001009bd20000400003dd75694
noncomputable def c2294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c6601556f63378002aa5000e01556d4003af375b500002aaea7400066eba9d00000008a040005575281000175d4a040768002aa5
noncomputable def c2294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137246898140) c2294tll c2294tlr
noncomputable def c2294trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26f8e6ebccd00000114e08ed88aabccd9be22aaf334ed8e6ebccd8cdf55e6f14076dd79bc56c66bcdd6f5f19af375bd01db55e6f16337dd79bc5
noncomputable def c2294trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9be2bcde6bced880559af9be201566bced8af379af01db9bae35a3378aab8e601da000122a337800048a01da2aae35a337e6eb8e6
noncomputable def c2294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48911234) c2294trl c2294trr
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137149232573) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2ebcd5795e6f75d6aba8055cdd62aac0010000), (unpackWindows 8 3 5 0x7c66d8ce6f89db18cde03b40038000), c2294t⟩
theorem c2294tll_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tll.values = true := by
  decide +kernel
theorem c2294tlr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tlr.values = true := by
  decide +kernel
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137246898140) c2294tll c2294tlr (by decide +kernel) c2294tll_closed c2294tlr_closed
theorem c2294trl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294trl.values = true := by
  decide +kernel
theorem c2294trr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294trr.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48911234) c2294trl c2294trr (by decide +kernel) c2294trl_closed c2294trr_closed
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137149232573) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 15406703467
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cff403fd0cff4f0fdfc0f430fdfc3f40ff1000c7f0310cff00000fc000303c0fff0f03d
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffffc3fff3ff3fffbf0fe3cffbf03f03fc8f032003c8fffd03ff43ffdffff4f0fe
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 21806703467
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd3cff4f0fd3c0f430fd00ff43ffc000c4303c00003f0000cff00ff1
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfffffff3fffbf03ffc3fc0ff23c3f8f0320fff4fffd003c8f3fe
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 23086703467
noncomputable def c2297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff40ff13c0f430fd0cff03ffc00003f0000c0f00031
noncomputable def c2297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffffc0fff0fffcffcf3fe003c80ff23c3f8fffe
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2297t⟩
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297tl.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297tr.values = true := by
  decide +kernel
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 1342703467
noncomputable def c2298tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec60053ac46318000ab132c60002ac401d829aeb10003800279400000000400ef4800010065520000400003cd73794
noncomputable def c2298tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339c8a6b7dccb3229adf70f9c8a6b7dc667229adf70ecc8a6b7dc6658014eb133960053ac401f229adf718cc8a6b7dc
noncomputable def c2298tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071057812164) c2298tlll c2298tllr
noncomputable def c2298tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf960a6bbb13b1829aeec58c60a6bbb1cb1829aeec58ca80029a5000135cca040000a6b99d01de000a6940760a6bbb1
noncomputable def c2298tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1de000122800000453820000b994e098c600535d5ce5829aeec400380535bd3b18014d7572c600535d5
noncomputable def c2298tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758263163825) c2298tlrl c2298tlrr
noncomputable def c2298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c2298tll c2298tlr
noncomputable def c2298trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32c64d77cb201d935df2c8ec64d77cb2631935df2c8eca80538ae3e5e014e2b999780538aece5e014e2b8003cd77cb2
noncomputable def c2298trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x667335df2cb2cccd77cb23e7335df2c8ecccd77cb2665935df2cb3964d77cb201f335df2c98cccd77cb2
noncomputable def c2298trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071138700466) c2298trll c2298trlr
noncomputable def c2298trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf9c8a7163f3b3229c58fd8cc8a7163fcb3229c58fc003cd7163f632a000a33b2ca80028ce01de29ae33807c8a7163f
noncomputable def c2298trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d829c595d9960051657ce58014595f2c60051657ce7229c58fcec600516576318014595cf960051657
noncomputable def c2298trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1760008017471) c2298trrl c2298trrr
noncomputable def c2298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546784693426) c2298trl c2298trr
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1703625622666) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4d7300a629ac0010000), (unpackWindows 18 3 5 0x339cb3393e7396658cc9d9901f2c654077e72c66587cb32c6318c3b1803b00038000), c2298t⟩
theorem c2298tlll_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tlll.values = true := by
  decide +kernel
theorem c2298tllr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tllr.values = true := by
  decide +kernel
theorem c2298tll_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071057812164) c2298tlll c2298tllr (by decide +kernel) c2298tlll_closed c2298tllr_closed
theorem c2298tlrl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tlrl.values = true := by
  decide +kernel
theorem c2298tlrr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tlrr.values = true := by
  decide +kernel
theorem c2298tlr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758263163825) c2298tlrl c2298tlrr (by decide +kernel) c2298tlrl_closed c2298tlrr_closed
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c2298tll c2298tlr (by decide +kernel) c2298tll_closed c2298tlr_closed
theorem c2298trll_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trll.values = true := by
  decide +kernel
theorem c2298trlr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trlr.values = true := by
  decide +kernel
theorem c2298trl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071138700466) c2298trll c2298trlr (by decide +kernel) c2298trll_closed c2298trlr_closed
theorem c2298trrl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trrl.values = true := by
  decide +kernel
theorem c2298trrr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trrr.values = true := by
  decide +kernel
theorem c2298trr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1760008017471) c2298trrl c2298trrr (by decide +kernel) c2298trrl_closed c2298trrr_closed
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546784693426) c2298trl c2298trr (by decide +kernel) c2298trl_closed c2298trr_closed
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1703625622666) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 7742703467
noncomputable def c2299tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0f3cfcf3c3c0003c0030f033c
noncomputable def c2299tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f43f13ff3ffc00c4c3d
noncomputable def c2299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2299tll c2299tlr
noncomputable def c2299trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cbc320ff4ffdfff40f2
noncomputable def c2299trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffeffcbc3ef3f8ccf
noncomputable def c2299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2299trl c2299trr
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2299t⟩
theorem c2299tll_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tll.values = true := by
  decide +kernel
theorem c2299tlr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tlr.values = true := by
  decide +kernel
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2299tll c2299tlr (by decide +kernel) c2299tll_closed c2299tlr_closed
theorem c2299trl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299trl.values = true := by
  decide +kernel
theorem c2299trr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299trr.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2299trl c2299trr (by decide +kernel) c2299trl_closed c2299trr_closed
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 9022703467
noncomputable def c2300tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf303fc00003c00fc00c3c
noncomputable def c2300tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf40f13ff3ffc00c43f1
noncomputable def c2300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2300tll c2300tlr
noncomputable def c2300trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbc32fcc80f20ff4ffd03f4cfdf3f7ffd
noncomputable def c2300trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fcfeffcbc3efcfbffe
noncomputable def c2300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2300trl c2300trr
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2300t⟩
theorem c2300tll_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tll.values = true := by
  decide +kernel
theorem c2300tlr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tlr.values = true := by
  decide +kernel
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2300tll c2300tlr (by decide +kernel) c2300tll_closed c2300tlr_closed
theorem c2300trl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300trl.values = true := by
  decide +kernel
theorem c2300trr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300trr.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2300trl c2300trr (by decide +kernel) c2300trl_closed c2300trr_closed
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 14142703467
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd30f40310fc7c3d3ff0cfcf3f0c3c0003c00f0f3ffc
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff3fbffef3fc0f20fcbffd0ff4ffdf0cbc3e
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 15422703467
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f4ffc00c4c3c0003c0033f03f1
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff8cfff3fc3f2f0fbc323ff7ffd03cbcfe
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 16702703467
noncomputable def c2303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f4ffc00c4c3c0003c0033f03f1
noncomputable def c2303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff8cfff3fc3f2f0fbc323ff7ffd03cbcfe
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2303t⟩
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tl.values = true := by
  decide +kernel
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tr.values = true := by
  decide +kernel
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 20542703467
noncomputable def c2304tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c33f0c3cf0f0f3cf3003c00003c00fc03fc0
noncomputable def c2304tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4c3df0f4f3d00c43310ff0ffcfff03f1
noncomputable def c2304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2304tll c2304tlr
noncomputable def c2304trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2ffcbf3203cbcf23ff7ffd33f7cfd0ff7c32
noncomputable def c2304trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffefcf8cfef3f8cff
noncomputable def c2304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2304trl c2304trr
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2304t⟩
theorem c2304tll_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tll.values = true := by
  decide +kernel
theorem c2304tlr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tlr.values = true := by
  decide +kernel
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2304tll c2304tlr (by decide +kernel) c2304tll_closed c2304tlr_closed
theorem c2304trl_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304trl.values = true := by
  decide +kernel
theorem c2304trr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304trr.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2304trl c2304trr (by decide +kernel) c2304trl_closed c2304trr_closed
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 21822703467
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f4ffc00c4c3c0003c0033f03f1
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff8cfff3fc3f2f0fbc323ff7ffd03cbcfe
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 20494711467
noncomputable def c2306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d00c4f3cfcf033130f0cc0f303f000003c000303c3c
noncomputable def c2306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f333bccec0fc0f2f3cbc323cf7f3dfcc80ce
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2306t⟩
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tl.values = true := by
  decide +kernel
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tr.values = true := by
  decide +kernel
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 21774711467
noncomputable def c2307tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1000c430f13c3c433fc00003f0000c0f03ffc
noncomputable def c2307tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc8f032003c8fff13cfc40ff10ffc4f03d
noncomputable def c2307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2307tll c2307tlr
noncomputable def c2307trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0ff38ffce300fcf3ce3c33803ce0cf380fce
noncomputable def c2307trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff303ffc0ff00fffc3ff
noncomputable def c2307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c2307trl c2307trr
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2307t⟩
theorem c2307tll_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tll.values = true := by
  decide +kernel
theorem c2307tlr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tlr.values = true := by
  decide +kernel
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2307tll c2307tlr (by decide +kernel) c2307tll_closed c2307tlr_closed
theorem c2307trl_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307trl.values = true := by
  decide +kernel
theorem c2307trr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307trr.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c2307trl c2307trr (by decide +kernel) c2307trl_closed c2307trr_closed
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 1310711467
noncomputable def c2308tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b657a5e8a0ed480027c400257a5e8a0ed94697a284b651a5e8a0ed95e97a284b6401468a00090051a283b6401468a12f4800010000000000400ed48000100000e0009a500094697a28
noncomputable def c2308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a968a34bc900014bd2f240000a34bc901da000a295a9780028a501da28d2f24ed4d2f46dc4b534bd1b712d48a346dc000e28d1b70ed48a346dc000f4bd1b700000002281
noncomputable def c2308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1293993125828) c2308tll c2308tlr
noncomputable def c2308trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed4de975364b537a5d4d92d4c697536000f1a5d4d8ed4c697536000f7a5d4d8076800048a6a5e000122800046973826a5b4bd2f24000004538200017a5ce080038051536
noncomputable def c2308trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x76d2ea9276a5b4baa49c0768a2a927000028aa47c00052ea91f6a5a28aa49da96c6974d201db7a5d349a9680514d24b5201454f807680514d201db1a5d349a96de974d2
noncomputable def c2308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019115541822) c2308trl c2308trr
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31896587209) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17a5e34bd2f4146801440010000), (unpackWindows 7 3 5 0xd4bda9680ed4b5276a40038000), c2308t⟩
theorem c2308tll_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tll.values = true := by
  decide +kernel
theorem c2308tlr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tlr.values = true := by
  decide +kernel
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1293993125828) c2308tll c2308tlr (by decide +kernel) c2308tll_closed c2308tlr_closed
theorem c2308trl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308trl.values = true := by
  decide +kernel
theorem c2308trr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308trr.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019115541822) c2308trl c2308trr (by decide +kernel) c2308trl_closed c2308trr_closed
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31896587209) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 2590711467
noncomputable def c2309tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x310c3f0f0fcfc3f0f03c00003f0000c0f3f03c
noncomputable def c2309tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2fc0f4f032fc0cbc0f1f00c400f1303c4f03d
noncomputable def c2309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2309tll c2309tlr
noncomputable def c2309trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cefcfc8f00efc03833f23c3cbf0f200fc8f3f2
noncomputable def c2309trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3c330f3cc3ff00ffc338300f3c03c030f
noncomputable def c2309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c2309trl c2309trr
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2309t⟩
theorem c2309tll_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tll.values = true := by
  decide +kernel
theorem c2309tlr_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tlr.values = true := by
  decide +kernel
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2309tll c2309tlr (by decide +kernel) c2309tll_closed c2309tlr_closed
theorem c2309trl_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309trl.values = true := by
  decide +kernel
theorem c2309trr_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309trr.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c2309trl c2309trr (by decide +kernel) c2309trl_closed c2309trr_closed
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 3870711467
noncomputable def c2310t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c0c800f20c338003100003f0000c0f0f03d
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2310t⟩
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310t.values = true := by
  decide +kernel
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 7710711467
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc7fcc00c0f03c3cff003f30000003f00003003f0c0
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f003c830ce0f338fc323f0f4f33d3c0c8f332
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 8990711467
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4303c0f0f00031fcc03f0c000003f000ff003fcc0
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f003c830ce0f338fc323f0f4f33d3c0c8f332
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 10270711467
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x313c0f7fcc00c0f03c3c0cc03f30000003f000ff003f0c0
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00f20c3383cce030c8fc323f0f4f33d3c0c8f332
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 14110711467
noncomputable def c2314tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4be77a5e8a0ef480027c400277a5e8a0ef9c697a284be71a5e8a0ef9de97a284be601468a00098051a283be601468a12f4800010000000000400ed48000100000e0009a50009c697a28
noncomputable def c2314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e978a34bcd00014bd2f340000a34bcd01da000a295e9780028a501de28d2f34ef4d2f47dc4bd34bd1f712f48a347dc000e28d1f70ef48a347dc000f4bd1f700000002281
noncomputable def c2314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302583060420) c2314tll c2314tlr
noncomputable def c2314trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f4c69753e000f7a5d4f8003c69753e3bd201454f92f4805153e3bd31a5d4f8076800048a7a5e000122800046973827a5f4bd2f34000004538200017a5ce080038051536
noncomputable def c2314trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77d2ea9a77a5f4baa69c0778a2a9a7000028aa67c00052ea99f7a5e28aa69de97c6974d201df7a5d349e9780514d24bd37a5d4f807780514d201df1a5d349e97de974d2
noncomputable def c2314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027804329278) c2314trl c2314trr
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32165022669) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17a5e34bd2f4146801440010000), (unpackWindows 7 3 5 0xf4bc07780ed4bd277a40038000), c2314t⟩
theorem c2314tll_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tll.values = true := by
  decide +kernel
theorem c2314tlr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tlr.values = true := by
  decide +kernel
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302583060420) c2314tll c2314tlr (by decide +kernel) c2314tll_closed c2314tlr_closed
theorem c2314trl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trl.values = true := by
  decide +kernel
theorem c2314trr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trr.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027804329278) c2314trl c2314trr (by decide +kernel) c2314trl_closed c2314trr_closed
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32165022669) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 16670711467
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c8f03dfc0f4f0323c0f3f03c00003f0000c0f00031
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfc033f0ccfcf33f0c338f0ce0c3c8f0f2fc3cbf0ce
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 20510711467
noncomputable def c2316tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff303f0c003303f30000003f000ff00000c0
noncomputable def c2316tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f000fc0c3f0333cfc0f03c3cff0f3f33c
noncomputable def c2316tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c2316tlll c2316tllr
noncomputable def c2316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0cbf0323f0cbf33dff0f4f33d3c0cbf03d00cc4f03dff3f00cfc0f3f0fcfc000c4fc3d
noncomputable def c2316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c2316tll c2316tlr
noncomputable def c2316trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038fcf2ff3cbf0f2fccc800f23c3c80cf2
noncomputable def c2316trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc338f30efcc3bfc0efc0383c0e3f038330e
noncomputable def c2316trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2316trll c2316trlr
noncomputable def c2316trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfc333f3ccfffc3f0f0fcfc3f00cfff03f0c0fcf03fff33bf0ce0f338fcce000fc0c3f
noncomputable def c2316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c2316trl c2316trr
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xfcf0c0), c2316t⟩
theorem c2316tlll_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tlll.values = true := by
  decide +kernel
theorem c2316tllr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tllr.values = true := by
  decide +kernel
theorem c2316tll_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c2316tlll c2316tllr (by decide +kernel) c2316tlll_closed c2316tllr_closed
theorem c2316tlr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tlr.values = true := by
  decide +kernel
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c2316tll c2316tlr (by decide +kernel) c2316tll_closed c2316tlr_closed
theorem c2316trll_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trll.values = true := by
  decide +kernel
theorem c2316trlr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trlr.values = true := by
  decide +kernel
theorem c2316trl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2316trll c2316trlr (by decide +kernel) c2316trll_closed c2316trlr_closed
theorem c2316trr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trr.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c2316trl c2316trr (by decide +kernel) c2316trl_closed c2316trr_closed
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 21790711467
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0f4fc3d000c430fc0f3f00cf10c0f3f0c0ff303fc0000003f000fcc003c3c
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc033f0f338f30e0c338303f3c03800f200fc8fc32003f4f0323ccc8fc0e
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 23070711467
noncomputable def c2318tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xea9aaf300038a2abcc3dea28aaf32b7a8a2abcc000e0009a50f7a80027c400000000400ed48000100abd20000402b7a80027c4
noncomputable def c2318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f57800048a0001154ce080004d5338201da000122af5780028a5adeaa9aaf30000000228101da000a2940000045382
noncomputable def c2318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063719971788) c2318tll c2318tlr
noncomputable def c2318trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3deb154d578f7a805153eadea01454f8003c55355e01ef354eaaaf5bcd53aaabd6e0146aa807bc553aaabd6f154eaa80038051536
noncomputable def c2318trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f5baa6a9d701ee28aa75ef5b8a2a9d701eea9aa75c0000a2a99f000f354d578f7acd5355eadeb354d5780002a6a99f
noncomputable def c2318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987893536094) c2318trl c2318trr
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33152113322) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1354e2a9805154d428a80010000), (unpackWindows 8 3 5 0xbd6e03deb7a9ef5bd5e03b40038000), c2318t⟩
theorem c2318tll_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tll.values = true := by
  decide +kernel
theorem c2318tlr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tlr.values = true := by
  decide +kernel
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063719971788) c2318tll c2318tlr (by decide +kernel) c2318tll_closed c2318tlr_closed
theorem c2318trl_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318trl.values = true := by
  decide +kernel
theorem c2318trr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318trr.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987893536094) c2318trl c2318trr (by decide +kernel) c2318trl_closed c2318trr_closed
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33152113322) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 21806711467
noncomputable def c2319tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd000c4f03d0c3f433fc00003f0000c0f03ffc
noncomputable def c2319tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc8f032003c83ffd0cff4f3fd03ff4fffd
noncomputable def c2319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2319tll c2319tlr
noncomputable def c2319trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f0fff8fffe3c0fcf3fe3c3f803fe0cff80ffe
noncomputable def c2319trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf3ff3c3fff0ff0cffff3ff
noncomputable def c2319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c2319trl c2319trr
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2319t⟩
theorem c2319tll_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tll.values = true := by
  decide +kernel
theorem c2319tlr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tlr.values = true := by
  decide +kernel
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2319tll c2319tlr (by decide +kernel) c2319tll_closed c2319tlr_closed
theorem c2319trl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319trl.values = true := by
  decide +kernel
theorem c2319trr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319trr.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c2319trl c2319trr (by decide +kernel) c2319trl_closed c2319trr_closed
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 2622711467
noncomputable def c2320tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x310c3f0f0fcfc3f0f03c00003f0000c0f3f03c
noncomputable def c2320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2f03f4f032fc0c800fdf00f4f03dfc0f4c0fd
noncomputable def c2320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2320tll c2320tlr
noncomputable def c2320trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fefcfc8f03efc0f833f23c3cbf0f200fc8f3f2
noncomputable def c2320trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3c33cf3cf3ff0cffc3f830cf3c33c03cf
noncomputable def c2320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2320trl c2320trr
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2320t⟩
theorem c2320tll_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tll.values = true := by
  decide +kernel
theorem c2320tlr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tlr.values = true := by
  decide +kernel
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2320tll c2320tlr (by decide +kernel) c2320tll_closed c2320tlr_closed
theorem c2320trl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320trl.values = true := by
  decide +kernel
theorem c2320trr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320trr.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2320trl c2320trr (by decide +kernel) c2320trl_closed c2320trr_closed
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 7742711467
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4303c0f0f0003103c03ff0000003f000ff003f3c0
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf003c830fe0f3f8fc323f0f4ff3d3c0c8ff32
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 9022711467
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1dec8b27940000045382000135d0a0407780029a501de28b2794efc8053bac3bf3164eeb0003800279400000000400ef48000100000f35d1e500000002281
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bf2014597cefcc59165f01dec9af3480000a6ba1f0000c9ae87df9b8a2c8ce7e6ec8b2338003c5935be01de000122800380535be7e6e000a3380778a6bcd2
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48780162) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x135d22c980538b2201459160a2c64d629ac0010000), (unpackWindows 4 3 5 0x3bf203bc0038000), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48780162) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 14142711467
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf032fc0c8f03dfc3f00031fc0f7f03c0c3f0303c00003f0003c0f0f0fc
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fffc3fc03ff0cffff0fe0c3fc30fe3c0fbf03e3c3f8f0ff
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 16702711467
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3c0c800f20c3f8003100003f0000c0f0f03d
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 20542711467
noncomputable def c2325tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff033fc3cff3f3fc0c0f03f3c00003f00003f03f0fc
noncomputable def c2325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc8f032003c80cf203cc4f03d3fff3fffc000c7f03d
noncomputable def c2325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2325tll c2325tlr
noncomputable def c2325trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffbf3fe0fff8fffefc3f833fefc0f830fe3c3f8f3fe
noncomputable def c2325trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03ffc3fff3fffcf3fffc3fc03ff0cffff3ff
noncomputable def c2325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c2325trl c2325trr
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2325t⟩
theorem c2325tll_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tll.values = true := by
  decide +kernel
theorem c2325tlr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tlr.values = true := by
  decide +kernel
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2325tll c2325tlr (by decide +kernel) c2325tll_closed c2325tlr_closed
theorem c2325trl_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325trl.values = true := by
  decide +kernel
theorem c2325trr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325trr.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c2325trl c2325trr (by decide +kernel) c2325trl_closed c2325trr_closed
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 21822711467
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd000c40ff13c0f433fc00003f0000c0f03ffc
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3fff803ff0cffcf0fe003c80ff20c3f8f3fe
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 1281919467
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031c0c4c3dc0f0c3c0003c0000f3c3c
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccf2f0c80f2c3cbcf2
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 2945919467
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dc0f4c3d00c4f3cfcf003df0f3cc030f03000003c00fc0033c
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff30c0c3330c0cf33cbf3203cbf3dccf4f3df0cbcf2
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 3009919467
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d00f40310cc703d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcc3030ccc3033ff3203cbf3dccf4f3df0cbcf2
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 3845119467
noncomputable def c2330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c0c4c3df0f7c3c0003c0030f0031
noncomputable def c2330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00ec3c8cf2f3cb00e
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2330t⟩
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tl.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tr.values = true := by
  decide +kernel
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 3848319467
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c0c4c3df0f7c3c0003c0030f0031
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00ec3c8cf2f3cb00e
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
