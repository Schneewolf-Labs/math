import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c2509M : Machine 4 := unpackMachine4 805079357
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cccfe0cf43f2f3f80f130f4ccc00c3c0cf0c7c3d
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 808279357
noncomputable def c2510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cc3f233fbcfe03c7c3d00c0cccf0c433d
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2510t⟩
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  decide +kernel
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 885079357
noncomputable def c2511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fcbc3e03c4030333033d
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2511t⟩
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  decide +kernel
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 891479357
noncomputable def c2512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff33ffbcfe0ffbffef0f833d0fc8fcc00c0ccc03c4cfe
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2512t⟩
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  decide +kernel
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 4737879357
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf433dccf4f3df3300f100c0c3033330f1
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0fcfc8ff2c3f70320fcbff2
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 8577879357
noncomputable def c2514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f30cc33d0fcbc3330f40f100f7c0c00c0c0c3333c3d
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  decide +kernel
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 17537879357
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0ffcfdf0c83f203c433d00c3c303330cfd
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 21377879357
noncomputable def c2516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cf303c4030333033d
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2516t⟩
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  decide +kernel
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 6209879357
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d3cf7f3d03c70f100c0cccf33033d
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3cf00f3fcbff2fff43f2cfc8033
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 837119357
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f30f0c0330cccc3c33f000c3030ccc0c0c
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce03cc3f23038f0e00f433d03c4cf13fc40f2
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 843519357
noncomputable def c2519tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cf7c33d00cf4c03df00f7033d003c430cccc3333030000c03030cc03300f1
noncomputable def c2519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0038f00ef0fcb03f230fc8c00ef03cbc032303cbc0fdc03f4c0fdc00c803f2
noncomputable def c2519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2519tll c2519tlr
noncomputable def c2519trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cf0cf33c3cc30f3cc3cff0f33c33830cecc338f30e0cc3b330efcc3bf0ce
noncomputable def c2519trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcc33f330fcfc3f3ccfcffcf300fcf3cf3f33cc3cf33f3cf03f3
noncomputable def c2519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c2519trl c2519trr
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2519t⟩
theorem c2519tll_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tll.values = true := by
  decide +kernel
theorem c2519tlr_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tlr.values = true := by
  decide +kernel
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2519tll c2519tlr (by decide +kernel) c2519tll_closed c2519tlr_closed
theorem c2519trl_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519trl.values = true := by
  decide +kernel
theorem c2519trr_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519trr.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c2519trl c2519trr (by decide +kernel) c2519trl_closed c2519trr_closed
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 2571399377
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e003c3f200c80f2003803103c4c0c00c0c3033300cd
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 15371399377
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33803f00380f20fc830e0334c3103c4c0c00c0c303330032
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 843439377
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cb0f233cb032c33403203cb0f1f3300f1f03003030c0c0c33300cd
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33fc3b30e3c38333f03b00e303bff2cfc8ff2003830e
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 2571479377
noncomputable def c2523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c80fd03c70f1c3f4cccf330c0c00c0c30f033031
noncomputable def c2523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38c0f303830ecc38ff200383f2c3c8cf2cfcb00e
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2523t⟩
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tl.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tr.values = true := by
  decide +kernel
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 15371479377
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00c80f1c3c40fd3333ccc00c0c303033c31
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce30fc30ecc38f0e3fc800ec3c83f2cfcb00e
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 843519377
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203cb0fd00cb0f2c3c7ccc03c4c0c00c0c3033300fd
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3333bccecfcf30e3c3b00effc800e0c3bf0e
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 78591377
noncomputable def c2526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30fc800e0c380f1033400c00c0c303330032
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2526t⟩
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  decide +kernel
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 78671377
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f103f70fd3333ccc00c0c3000300f1
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf0ec00c0c3303830e0fcb3f23fcb30e
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 142591377
noncomputable def c2528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30c380030fc803203c800e003403103c4c0c00c0c3033300cd
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2528t⟩
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  decide +kernel
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 142599377
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30fc800e0c380f10034ccc00c0c0c00c40f2
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 142671377
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2f3f403d33f4c3203c7ccc00c4c0c00c3c3033330f1
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3000cf0efc3b0030c3b00ef03bff2cfc8ff2003b30e
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 142679377
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233c803d03c70f103cbccc00c7c0c00c0c0c3333031
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30f0033c38003300cc0e0c3800ecfc8ff2c03b30e
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 206575377
noncomputable def c2532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30fc800e0c380f1033400c00c0c303330032
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2532t⟩
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  decide +kernel
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 206583377
noncomputable def c2533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30c380030fc803203c800e003403103c4c0c00c0c3033300cd
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2533t⟩
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  decide +kernel
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 206591377
noncomputable def c2534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3f2003830e03c40cd00c0c303330032
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2534t⟩
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  decide +kernel
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 206615377
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc30000c00c300038003200fc8030e033c43ccc003c40330000c030300c33000cd
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 206623377
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3200cc400f100334330c000c030300c03030cc
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c000300c0c0c0e033c803f200038030e
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 206631377
noncomputable def c2537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd0c33000f10033433f0000c030300c3c03ff0
noncomputable def c2537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c030e0000c03f2000c8033203cc8000e
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c2537t⟩
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tl.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tr.values = true := by
  decide +kernel
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 206639377
noncomputable def c2538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0c30c383f2003800300c80f10334c0c00c0c3033300f2
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2538t⟩
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  decide +kernel
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 206655377
noncomputable def c2539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30fc800e0c380f103f4c0c00c0c303330032
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2539t⟩
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  decide +kernel
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 206671377
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80fdc3f4032f3300f100c0c3033330f1
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c003c00c0c30c3b30e3fc800e3038f0e
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 206711377
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3f2003830e03c40fd00c0c303330032
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 1550567377
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c380c303c403033303f2
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 2830567377
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f003830e000c0f103c8ccc00c0c0c00c43f2
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 15630567377
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c380ce030c0f100c0ccc30c43f2
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 718591377
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc3f2003830e33300f100c0c3030300cd
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 718671377
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0f103f70fd3333ccc00c0c3030300f1
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f30c3b30e003b00e3038f0e
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 782615377
noncomputable def c2547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f300c8f0d03343f203c400c333033000c0c303cc0c0d
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2547t⟩
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  decide +kernel
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 782695377
noncomputable def c2548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133303cc3f30ff000c0cf00fc00cc
noncomputable def c2548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc830e03ccffd30f4cfd0ff4332
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2548t⟩
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tl.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tr.values = true := by
  decide +kernel
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 782703377
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30fc83fd3ff430e03f43f130f4fcc00c0ccc03c4cfd
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 846575377
noncomputable def c2550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203c70f13334ccc00c3c30c033ccc
noncomputable def c2550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33c3b03303cc30ecfc8ff2303b30e
noncomputable def c2550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2550tl c2550tr
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2550t⟩
theorem c2550tl_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550tl.values = true := by
  decide +kernel
theorem c2550tr_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550tr.values = true := by
  decide +kernel
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2550tl c2550tr (by decide +kernel) c2550tl_closed c2550tr_closed
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 846583377
noncomputable def c2551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c8ccdc3c700d30cbccc00c4c0c00c3c3033300f1
noncomputable def c2551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f33c38033c0ccc0e0c3800ecfc8ff2c03b30e
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2551t⟩
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tl.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tr.values = true := by
  decide +kernel
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 846591377
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8ccd30c83f2f3300f100c3c3033330f1
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cf30ec038c0e0c38f0e
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 846615377
noncomputable def c2553tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccdcc3340ccd033c43ccc003c430cd30c30f33000c300330000c0f0300ccc030cc
noncomputable def c2553tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf3303cc0cf3300cc330eccc3800f3cc03803f20c0383c32cc0c80c32cf0c8030e
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2553t⟩
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tl.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553tr.values = true := by
  decide +kernel
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 2) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 846631377
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4ccd30cbccc00c3c3033300f1
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf30e3fc8c0e0c38f0e
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 846655377
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203c70f133f4ccc00c3c30f033ccc
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33c3b03303cc30ecfc8ff2303b30e
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 846671377
noncomputable def c2556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cfdf3f4c32f3300f100c3c3033330f1
noncomputable def c2556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cc0f30c3b30effc8c0ef038f0e
noncomputable def c2556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2556tl c2556tr
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2556t⟩
theorem c2556tl_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tl.values = true := by
  decide +kernel
theorem c2556tr_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tr.values = true := by
  decide +kernel
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2556tl c2556tr (by decide +kernel) c2556tl_closed c2556tr_closed
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 3470567377
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233cbcf20fcb03103c4ccc00c3c0cf3330f1
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc0f30cfc3303ccf0efc3830e303bc0ecc3b033
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 16270567377
noncomputable def c2558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f230c7c3100c0cccf3300f1
noncomputable def c2558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0f300ff03fc338ccecc38f0e03380f3
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2558t⟩
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tl.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tr.values = true := by
  decide +kernel
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 2587399377
noncomputable def c2559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ccc00c4c0c00c0c303cc0f0c
noncomputable def c2559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c30e003c3f2033403203c800e
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2559t⟩
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tl.values = true := by
  decide +kernel
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tr.values = true := by
  decide +kernel
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 859439377
noncomputable def c2560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333303830e0fc803233c800e03c7f0c3330f3000c0c30f0300cd
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2560t⟩
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  decide +kernel
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 2587479377
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7cccc0c7331f033f0c00c0c303cc0ccc
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c30e3c38c0f3fc800e00c8cf20fc8c0e
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 15387479377
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4ccc00c0c303cc0fcc
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfce30fc30e03f40320fc8cce
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 1566567377
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0300c03030030c03f2000c030cc003c4030e
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 2) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 2846567377
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0c3003c003003830e0c0c0f20cc40f133300303030f0c00c43f2
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 15646567377
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc00ce0300c0303003c403f2000c030cc0c0c4030e
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 862575377
noncomputable def c2566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f20c38c323334fcd3cc8ccccc330ccf3c0030f0c3f30c0300f1
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2566t⟩
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  decide +kernel
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 862583377
noncomputable def c2567tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0037000d3003400f1000c70031c03c430cc0c033300c3c3c000303c0c3f030fc3c330cc
noncomputable def c2567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc83332cccc8f0320c0cb3032fc0c8f3cd0cf3733cd3c337c0cd0c33730cdfc337f3cd
noncomputable def c2567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2567tll c2567tlr
noncomputable def c2567trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c3b030e30c3bc00ec0038c00e00c3bc3f2c0fc8c3f2f03c800f2c03c8c0f200fc8000e
noncomputable def c2567trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc33cf0ccfc33f30cf0c33330cc3c33fc0cf30333c0cfc033c00ccc0330c0cc0c33
noncomputable def c2567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c2567trl c2567trr
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2567t⟩
theorem c2567tll_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567tll.values = true := by
  decide +kernel
theorem c2567tlr_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567tlr.values = true := by
  decide +kernel
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2567tll c2567tlr (by decide +kernel) c2567tll_closed c2567tlr_closed
theorem c2567trl_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567trl.values = true := by
  decide +kernel
theorem c2567trr_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567trr.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c2567trl c2567trr (by decide +kernel) c2567trl_closed c2567trr_closed
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 862615377
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333cf0ffc030c0cc0f3000c0c30f0c3f30
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf320fc830e3f3403203c40cd3334c32
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 862623377
noncomputable def c2569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fccf3c3ff000c3c30fcc0c0c
noncomputable def c2569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f2003830e30c8f320c34ccd3f340f2
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2569t⟩
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tl.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tr.values = true := by
  decide +kernel
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 862631377
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc830e30c8ccd3f34f323f33ff03333f3000c3c30f3c00f1
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 862695377
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f30ff0ffc0ccc33c3cf000c3c30fcc03f0
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf320fc830e3ff4c320fc4cfd0ff4332
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 862703377
noncomputable def c2572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f33cf000c3c30fcc3ff0
noncomputable def c2572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f20c38c3233f43fd3ff4f32
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2572t⟩
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tl.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tr.values = true := by
  decide +kernel
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 3486567377
noncomputable def c2573tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cccf330f0c00c0c0cf033f0c
noncomputable def c2573tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cb0f10cc733103c40f2
noncomputable def c2573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2573tll c2573tlr
noncomputable def c2573trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf0efc3bc0effc800e303830e
noncomputable def c2573trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3cc0ff03fcf3f0ccf33fccc00f
noncomputable def c2573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2573trl c2573trr
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2573t⟩
theorem c2573tll_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tll.values = true := by
  decide +kernel
theorem c2573tlr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tlr.values = true := by
  decide +kernel
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2573tll c2573tlr (by decide +kernel) c2573tll_closed c2573tlr_closed
theorem c2573trl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573trl.values = true := by
  decide +kernel
theorem c2573trr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573trr.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2573trl c2573trr (by decide +kernel) c2573trl_closed c2573trr_closed
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 8606567377
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00f030cc33333c3cc03f20c03830cc000c0f00c003c4030e
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 11166567377
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9e52000120c099800aa364a52000120f294800048300000194e08000006e81e0000000060000380037140000000ca040002a96a26
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x266055336c0048154b4f4cf2002a74c004aa969d39e6600032ac09980036bb0000374120c00052d44834cda000143c004806e9c3
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3520933659779) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x154b015400dc00280018000), (unpackWindows 9 3 5 0x66794cf33ccc099cf29ca5294a40048000), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3520933659779) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 21406567377
noncomputable def c2576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff200c3800f100fc403f23c33033cc000c000f00c330f3cc
noncomputable def c2576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3ffc3fcf3f3fc0fc0c3f0cccc3f3303c383f0e030ccf0f3
noncomputable def c2576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2576tl c2576tr
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2576t⟩
theorem c2576tl_closed : every (GhostNGram.checkLocal c2576M c2576S 2) c2576tl.values = true := by
  decide +kernel
theorem c2576tr_closed : every (GhostNGram.checkLocal c2576M c2576S 2) c2576tr.values = true := by
  decide +kernel
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 2) c2576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2576tl c2576tr (by decide +kernel) c2576tl_closed c2576tr_closed
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 1320199377
noncomputable def c2577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbcf13337ccd03c70f100c0cccf330cf1
noncomputable def c2577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3fe3ffbffe3cfbf3effc833eccf83fe
noncomputable def c2577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2577tl c2577tr
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2577t⟩
theorem c2577tl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tl.values = true := by
  decide +kernel
theorem c2577tr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tr.values = true := by
  decide +kernel
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2577tl c2577tr (by decide +kernel) c2577tl_closed c2577tr_closed
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 3880199377
noncomputable def c2578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd00cb0cdf3c40cd33340f1c3c4ccc00c0c30f330cf1
noncomputable def c2578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03cffe0ffb3fefffb33e3cfbff2cfc8ff20cfbf3e
noncomputable def c2578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2578tl c2578tr
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2578t⟩
theorem c2578tl_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tl.values = true := by
  decide +kernel
theorem c2578tr_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tr.values = true := by
  decide +kernel
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2578tl c2578tr (by decide +kernel) c2578tl_closed c2578tr_closed
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 7720199377
noncomputable def c2579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f0fc833e0ff8cf10334ccc00c0c3003c4ccd
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2579t⟩
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  decide +kernel
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 10280199377
noncomputable def c2580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fec03cc320fc833e03c4cf100c3c303330ccd
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2580t⟩
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  decide +kernel
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 14120199377
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0fcb0cdf3c40cd33340f1c3c4ccc00c0c30f330cf1
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fcff8ffefff8f3efcf833e3fcbff2ccf83fe
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 16680199377
noncomputable def c2582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2f3c4ccdf3340f1c3c4ccc00c3c30f330cf1
noncomputable def c2582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0fc3fecff8ffeccf8f3e3fcbff20cfbf3e
noncomputable def c2582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2582tl c2582tr
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2582t⟩
theorem c2582tl_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582tl.values = true := by
  decide +kernel
theorem c2582tr_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582tr.values = true := by
  decide +kernel
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2582tl c2582tr (by decide +kernel) c2582tl_closed c2582tr_closed
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 20520199377
noncomputable def c2583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f13fc0ccc00c0cf00fc0fcc
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0cf83fe0f34fcd0fcb03f
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2583t⟩
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tl.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 21800199377
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0fc833e0ff8cf100c0ccc03c4ccd
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 16680239377
noncomputable def c2585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf2f034ccdf337c3103c7c0c00c3c303330cf1
noncomputable def c2585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfccfef3fbc3e0fc8c3e0cf83fe
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2585t⟩
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  decide +kernel
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 1320279377
noncomputable def c2586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc0f0ff83f20cf8ffe33f4cf1f3c4ccc00c303003c7cfd
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2586t⟩
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  decide +kernel
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 3880279377
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdc0cb0fdf3c40fd33f40f1c3c4ccc00c0c30f330cf1
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cffe0ffb3fefffb33e3cfbff2cfc8ff20cfbf3e
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 14120279377
noncomputable def c2588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fef0ffcfd0fc833e03c4cf100c3c303330cfd
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2588t⟩
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  decide +kernel
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 16680279377
noncomputable def c2589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffbc3ff0c83f20cf8cf133f4ccc00c3c3003c7cfd
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2589t⟩
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  decide +kernel
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 20520279377
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc833e0ff8cf100c0ccc03c4cfd
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 21800279377
noncomputable def c2591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc833e0ff8cf100c0ccc03c4cfd
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2591t⟩
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  decide +kernel
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 2603399377
noncomputable def c2592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2f0c80f2f3370f13334c3200c4cccf330c0c00c3c30f0300f1
noncomputable def c2592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfb00fccfbc3e0cf8f3ec0fbff200fb3f2f3c83f23fc8c3e
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2592t⟩
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tl.values = true := by
  decide +kernel
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tr.values = true := by
  decide +kernel
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 15403399377
noncomputable def c2593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbccdc3c4ccdf0cbccc30c7c0c00c3c3033300f1
noncomputable def c2593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3fb03f3cfbf3e03fbc3e0cfbff2cfc8ff230fb33e
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2593t⟩
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tl.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tr.values = true := by
  decide +kernel
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 1323439377
noncomputable def c2594tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccccfc3c0c33330f000c3c3003c03f0
noncomputable def c2594tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf334ff1ff300f10fc7ff1
noncomputable def c2594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2594tll c2594tlr
noncomputable def c2594trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cfbff2f3c83f23fc8c3e
noncomputable def c2594trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffe33fbcfe0ffbffe
noncomputable def c2594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2594trl c2594trr
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2594t⟩
theorem c2594tll_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tll.values = true := by
  decide +kernel
theorem c2594tlr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tlr.values = true := by
  decide +kernel
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2594tll c2594tlr (by decide +kernel) c2594tll_closed c2594tlr_closed
theorem c2594trl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594trl.values = true := by
  decide +kernel
theorem c2594trr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594trr.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2594trl c2594trr (by decide +kernel) c2594trl_closed c2594trr_closed
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 2603439377
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233cb0f13337ccd3333ccc00c3c30f0300f1
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cf3efcf830f30fbc3e0fc8ff2ffc833e
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 3883439377
noncomputable def c2596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cb0f233cbc32f334c3203cb0f1f3300f1f030030f0c0c0c3330ccd
noncomputable def c2596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ffcfb33e3cf830ff0fb03e30fbff2cfc8ff200f833e
noncomputable def c2596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2596tl c2596tr
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2596t⟩
theorem c2596tl_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tl.values = true := by
  decide +kernel
theorem c2596tr_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tr.values = true := by
  decide +kernel
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2596tl c2596tr (by decide +kernel) c2596tl_closed c2596tr_closed
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 15403439377
noncomputable def c2597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233cbcf13337ccd33300f100c3c30f030cf1
noncomputable def c2597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcffefff833f33fbcfe30fbc3e0cf83fe
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2597t⟩
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tl.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tr.values = true := by
  decide +kernel
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 16683439377
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf334ccc00c3c30f0300f1
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc3ef3c83f230f833e
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 23083439377
noncomputable def c2599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c2599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323f37fcd30c8ccd3f33fcc03c7ccd
noncomputable def c2599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2599tll c2599tlr
noncomputable def c2599trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3fcbff200fbcf2fcc80f233c83f2
noncomputable def c2599trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff3f833f3cfc0fe0cf8f3efcf8cfe
noncomputable def c2599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2599trl c2599trr
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2599t⟩
theorem c2599tll_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tll.values = true := by
  decide +kernel
theorem c2599tlr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tlr.values = true := by
  decide +kernel
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2599tll c2599tlr (by decide +kernel) c2599tll_closed c2599tlr_closed
theorem c2599trl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599trl.values = true := by
  decide +kernel
theorem c2599trr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599trr.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2599trl c2599trr (by decide +kernel) c2599trl_closed c2599trr_closed
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 2603479377
noncomputable def c2600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc3e0cf83f233cbcf230fbcfd03c4cfd3330030f0c3c0cc0c7c32
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2600t⟩
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  decide +kernel
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 15403479377
noncomputable def c2601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4ccc00c3c30f033c31
noncomputable def c2601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef3fbc3e33c83f230f833e
noncomputable def c2601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2601tl c2601tr
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2601t⟩
theorem c2601tl_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tl.values = true := by
  decide +kernel
theorem c2601tr_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tr.values = true := by
  decide +kernel
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2601tl c2601tr (by decide +kernel) c2601tl_closed c2601tr_closed
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 3883519377
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f233cbcfdf0cbcf2c3c7ccc03c7c0c00c3c303330cfd
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf03fb0fecf3f33e3cfbc3effc8c3e0cfbf3e
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 10283519377
noncomputable def c2603tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc8f0f2fc3cbf032fc3f4f0320c3c800f13c333f0ccfc0300030fc0c0f00c0c330f0fd
noncomputable def c2603tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3c33cf3cf3cff3e03cf83f3effcf8f33e00cf8333e3c0f8f3f2fcfc8303efc0fbf33e
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2603t⟩
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603tl.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603tr.values = true := by
  decide +kernel
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 14123519377
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cfdf3f7c323333ccc00c3c30f0300f1
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcf83ff3ffc33e0fc8c3ef0f8f3e
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 15403519377
noncomputable def c2605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3e0fc8c3e0cfbc3233f7cfd3330030f0c3c0c03c4cf2
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2605t⟩
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  decide +kernel
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 16683519377
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdf0c8ccc00c3c30f0300f1
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe30fbc3e0cfbcfe
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 23083519377
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2f0c8cfdf3f4cf2ff33ccc3f33c0c00c3c3033300f1
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffffff83fe3ff83ff33f8f3efcfbc3effc8c3e0cfbcfe
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 110575377
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cc320fc833e33300f100c3c30c030ccd
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 110615377
noncomputable def c2609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330cfcc300c0c3033000c0c30f0c0f30
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c3f20cf803203c40cd3334c32
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2609t⟩
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 110631377
noncomputable def c2610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cc320fc833e33300f100c3c30c030ccd
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2610t⟩
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  decide +kernel
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 110695377
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccc0330cc33303f03fc0cf000c3c30f3c3ff0
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc33cc83f20cf8ffd30c8cfd03c43f10ff4332
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 110703377
noncomputable def c2612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ccccf30fccffc300c00c3c30f3c30cc
noncomputable def c2612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30fc833e330cc3233f43fd3ff4f32
noncomputable def c2612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2612tl c2612tr
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2612t⟩
theorem c2612tl_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tl.values = true := by
  decide +kernel
theorem c2612tr_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tr.values = true := by
  decide +kernel
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2612tl c2612tr (by decide +kernel) c2612tl_closed c2612tr_closed
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 174575377
noncomputable def c2613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff3e330f33effc833e3cfb3f2c0343f203c40303333cccc3c4ff2
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2613t⟩
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  decide +kernel
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 174591377
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2c33700d033403203c7cccc0c7c0c00c0c3033330f1
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3300cf3efcfbc030cf8c3ef0fbff2cfc8ff200fb33e
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 174599377
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf203cb0f1c0370f2c0c7ccc00c7c0c00c0c0c33300f1
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc3000cf3efcf8c030cf8c3ef0f803e3fcbff2c0fb33e
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 174615377
noncomputable def c2616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e330f30d03343f233300f100c0c300cc300d
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2616t⟩
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  decide +kernel
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 174671377
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3233c8cfdc3c703df3f7cccc0c7c0c00c3c3033300f1
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30ff3eccf8f3ef00cc3ef0f8ff20fcb3f2ffc833e
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 174679377
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2c0f4cf2f3cb03103c4ccc00c3c0cf3330f1
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff3e300fc030cfb33effc8c3ef0f8f3e
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 174695377
noncomputable def c2619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c33e330f3fdc3f43fd0fc83f13f300f13fc003033c03f0333303d
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2619t⟩
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  decide +kernel
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 238575377
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0f103370cd3333ccc00c0c3000300f1
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcf8c03c0f833ecfc8ff2ffcb33e
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 238583377
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303203c80cdc3c400dc337ccc00c4c0c00c0c3033300f1
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30ff3eccf8f3e300c03ec0f8ff20fcb3f2ffc833e
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 238591377
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80cdc337032f3300f100c0c3033330f1
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3e300ccc30cfb33effc803ec0f8f3e
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 238615377
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd033343ccc003c40cf10ccc33330000c3303000cc030cc
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30c30c3cc30c3cc300cf8c33e300c803f2300fb3003
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 238639377
noncomputable def c2624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203cb0cdc0cb0f2c3c7ccc03c4c0c00c0c3033300cd
noncomputable def c2624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0c303cc0ff03fcfb33e3cfb03effc803e0cf8c03
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2624t⟩
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tl.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tr.values = true := by
  decide +kernel
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 238655377
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fcb0f103f70fd3333ccc00c0c3030300f1
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcf8c03c0f833e3fcbff200fb33e
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 238671377
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80fdc3f7032f3300f100c0c3033330f1
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff3e300fc030cfb33effcb03e30f8f3e
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 238711377
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80fdc3f7032f3300f100c0c3033330f1
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3e300ccc30cfb33e3fcbff2c0f8f3e
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 1582567377
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccc3f30cf3e0cfb33efcf8ff20fcb3f203c40303333cccc3c7ff2
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 2862567377
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff203cb0f20fc803103c4ccc00c0c0cf3330f1
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30f00fc00cc03330cf3efcf833e00fb03eccf8003
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 15662567377
noncomputable def c2630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc833e0fcb3f23fcbc3103c7ccc00c0ccc30c70f1
noncomputable def c2630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccc3f30f03fc3f8cfe3cfbf3e03fbcfe
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2630t⟩
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  decide +kernel
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 430591377
noncomputable def c2631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3300cf0300f80320fc833e03c430c3330f3000c0c3000300cd
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2631t⟩
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  decide +kernel
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 430671377
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd00c8f0c33300f10030c0c00c0c303cc030c
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc33cf8c0300f8c3e0cfbc03
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 494591377
noncomputable def c2633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc30cf8c030fc803203c803e0c340f10034c0c00c0c3033300cd
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2633t⟩
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  decide +kernel
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 494671377
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d0cf4ccc00c3c30f0300f1
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c33ef00cc3ef0c8cf20fcbc3e
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 750591377
noncomputable def c2635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff23337ccd0fcbccc03c7c0c00c3c3033330f1
noncomputable def c2635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3e30cfc330cfb33ec0f8c3ef0f8f3e
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2635t⟩
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tl.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tr.values = true := by
  decide +kernel
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 750615377
noncomputable def c2636tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c2636tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdff300f10337ccc3c33f0c3330fcc
noncomputable def c2636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2636tll c2636tlr
noncomputable def c2636trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf83f23f37fcd00c803e
noncomputable def c2636trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff3330cfc333ccccf3
noncomputable def c2636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2636trl c2636trr
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2636t⟩
theorem c2636tll_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tll.values = true := by
  decide +kernel
theorem c2636tlr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tlr.values = true := by
  decide +kernel
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2636tll c2636tlr (by decide +kernel) c2636tll_closed c2636tlr_closed
theorem c2636trl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636trl.values = true := by
  decide +kernel
theorem c2636trr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636trr.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2636trl c2636trr (by decide +kernel) c2636trl_closed c2636trr_closed
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 750623377
noncomputable def c2637tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c2637tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3037c0d0c340f13f33fcc00c400d
noncomputable def c2637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2637tll c2637tlr
noncomputable def c2637trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3eff340f23337ccd3f343f2
noncomputable def c2637trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf33fcf8c33f0cff33
noncomputable def c2637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2637trl c2637trr
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2637t⟩
theorem c2637tll_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tll.values = true := by
  decide +kernel
theorem c2637tlr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tlr.values = true := by
  decide +kernel
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2637tll c2637tlr (by decide +kernel) c2637tll_closed c2637tlr_closed
theorem c2637trl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637trl.values = true := by
  decide +kernel
theorem c2637trr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637trr.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2637trl c2637trr (by decide +kernel) c2637trl_closed c2637trr_closed
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 750671377
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfc3e0fc8c3e0cf80f133f7c0c00c3c303333cfd
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 750695377
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4cfdff303cc3f300f13330ff0f030cf000c3c300fc3ccc
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3fcfbc33f3cfc3e0cf83f20ff433230f8f3e
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 750703377
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03c43f133f7ccc3f33c0c00c3c303333fcc
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f0cccf3f3cc33e3cf8c3efff43f2f0fbf3e
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 814695377
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fc833e03c40303333c3d
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 814703377
noncomputable def c2642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30cf8cf3fff43fd3ff43f233f43f1f0f4fcc00c0ccc03c7cfd
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2642t⟩
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  decide +kernel
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 878575377
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3f0fbc320fc833ef3340f1333700c00c3c303330c32
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 878583377
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2f33700d3337c3203c7ccc00c4c0c00c3c3033330f1
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330ccf3efcfbc330cfb03ef0fbff2cfc8ff200fb33e
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 878591377
noncomputable def c2645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8ccdf337c32f3300f100c3c3033330f1
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3e30cfc330cfb33effcb03ef0f8f3e
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2645t⟩
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tl.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 878615377
noncomputable def c2646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f2fc3cbf0cd003c4f0cdfc0c8f30cfcc33f00c000c3f0300cc3030cc
noncomputable def c2646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcccc30f3fc0cc33333ccccfc3eff0f80c3e3c0fbf03e0f0f8033e
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2646t⟩
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tl.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tr.values = true := by
  decide +kernel
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 878623377
noncomputable def c2647tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed9d3588e8bb6601d23a2ed9d2348e8bb6788d23a0003d358714000000006016938000180000e000dc50003e358714
noncomputable def c2647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2f88d34d41768e9ac2d002f48d34d5ab48003a1d0000000ca04000535828100018d60a06ed58074d25
noncomputable def c2647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3219584813288) c2647tll c2647tlr
noncomputable def c2647trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x176800058e6ad20000e0800000653820001ac14e08000469ac5d05da3a46934176c691a4d05dbac469340006b1ac5d
noncomputable def c2647trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2f8d61aec00b80036bb002f4d61aec176eb1a9e20001ac3ae781768e9a9e205db1a6a78aed58000483
noncomputable def c2647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 453534) c2647trl c2647trr
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3174403381) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6b1a8d343a6b1ac5358c46948d003a6b118d223a440018000), (unpackWindows 5 3 5 0x1705db76adab48000), c2647t⟩
theorem c2647tll_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647tll.values = true := by
  decide +kernel
theorem c2647tlr_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647tlr.values = true := by
  decide +kernel
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3219584813288) c2647tll c2647tlr (by decide +kernel) c2647tll_closed c2647tlr_closed
theorem c2647trl_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647trl.values = true := by
  decide +kernel
theorem c2647trr_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647trr.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 453534) c2647trl c2647trr (by decide +kernel) c2647trl_closed c2647trr_closed
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3174403381) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 878631377
noncomputable def c2648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef0c8ccdf334ccc00c3c3003c43f2
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2648t⟩
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  decide +kernel
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 878655377
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3f0f83f230f833ef3f40f133f7c0c00c3c303333c32
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 878671377
noncomputable def c2650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30fcbc3e0cf8cfdf3f4ccc00c3c3003c7c32
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2650t⟩
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  decide +kernel
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 3502567377
noncomputable def c2651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f0cf8c3ef0fbc33f3c80f133c8ccc00c3c0cc0c43f2
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2651t⟩
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  decide +kernel
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 8622567377
noncomputable def c2652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f30cfc3e0cfbc3300f80f10fcbc0c00c0c0c3330c3e
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2652t⟩
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  decide +kernel
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 16302567377
noncomputable def c2653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3f8cf303c43f200c0cccf0c433e
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2653t⟩
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  decide +kernel
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 21422567377
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0cf8cf303c403033303f2
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 190599377
noncomputable def c2655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0c03e03c83f20cf800d0cc40f133300303030f0c00c430d
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2655t⟩
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  decide +kernel
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 1598567377
noncomputable def c2656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c33e0fc43f2030cccc3f300f000c03300fc00f1
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2656t⟩
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  decide +kernel
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 2878567377
noncomputable def c2657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0cf83f200f80c303c40310cc4f0c00c0c0c33300f2
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2657t⟩
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  decide +kernel
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 16958567377
noncomputable def c2658t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f003fc303e00cf80cc3003c430f2000c0f00c0c33003f2
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2658t⟩
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658t.values = true := by
  decide +kernel
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 830575377
noncomputable def c2659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33333cccc33ff0c0330ccf3c3f30c3c3c3000c3030ccc33f0
noncomputable def c2659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30cf8f320fc83fe3f34f0d3334ff103c4cf13034c32
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2659t⟩
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tl.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tr.values = true := by
  decide +kernel
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 830591377
noncomputable def c2660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00c8c0cdfc034330df033400f1cc037300c000c330300c330f00d
noncomputable def c2660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cc0cf30c3cf30f33c3cc033e303ccc03e00fcb003ef00fbc0f3
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2660t⟩
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660tl.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660tr.values = true := by
  decide +kernel
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 12414567377
noncomputable def c2661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cf3e30f833e0ccc0f133cbf0c00c3c0c33303f2
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2661t⟩
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  decide +kernel
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 17598567377
noncomputable def c2662t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0c3fcf03e00cf80cf3003c4f0f2000c3f00c0c33003f2
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2662t⟩
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662t.values = true := by
  decide +kernel
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 4097775397
noncomputable def c2663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c3f200c80f2000cccc03c400c00c0c3030300cd
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2663t⟩
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  decide +kernel
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 4737775397
noncomputable def c2664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff0cc00f00cc0f20fc8c330334ccc03c400c00c0c303030032
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2664t⟩
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  decide +kernel
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 3844991397
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f03c83f200380f10334c0c00c0c303330032
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 3841799397
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c03203c83f233300f100c0c3030300cd
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 4097839397
noncomputable def c2667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c30303c83f2030c0f10334c0c00c0c303330032
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2667t⟩
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  decide +kernel
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 4737839397
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2c3c83f2c0cb0cd00c80f2c3c7ccc03c4c0c00c0c3033300cd
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3f00ff03f30ff3cff3333cf333ffc83333ccc00f
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 3854663397
noncomputable def c2669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c4c3d3333ccc00c0c303033c31
noncomputable def c2669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330f3c3c00fc03c30fcfc8ff203cb0f20fc8cce
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2669t⟩
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tl.values = true := by
  decide +kernel
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tr.values = true := by
  decide +kernel
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 3870663397
noncomputable def c2670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0fc803203c8cce30f7c3103c4c0c00c0c3033300fd
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2670t⟩
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  decide +kernel
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 3886663397
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c80f2c3f4c3d03f403203c7cccf0c4c0c00c0c3033330f1
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30fc03fc0fcc3ccfef3f8ff20fcb3f2ffc800f
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 3841879397
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0f103f70fd3333ccc00c0c3030300f1
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3cc0f0c3f30f3fc800fc3c83f2cfcb00f
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 5316967397
noncomputable def c2673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f00380c303c403033303f2
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2673t⟩
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  decide +kernel
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 5332967397
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f00380c303c403033303f2
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 5364967397
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c30f0ff803e03f80c30fc4fcc03c43f000c00f033303f2
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 5368167397
noncomputable def c2676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f00f80c303c403033303f2
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2676t⟩
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  decide +kernel
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 5374567397
noncomputable def c2677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f00f80c303c403033303f2
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2677t⟩
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  decide +kernel
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 5889903397
noncomputable def c2678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc30f0fc83fd3ff40f303f43f130f4fcc00c0ccc03c4cfd
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2678t⟩
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  decide +kernel
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 6011367397
noncomputable def c2679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0fe03cc3f200c0ccc03c4c3e
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2679t⟩
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  decide +kernel
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 10244991397
noncomputable def c2680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c00e0c380320fc40cd0fc8fcc0fc0ccc3cc003030c033003c00f1
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2680t⟩
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  decide +kernel
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 10270663397
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4ccc00c0c303cc0fcc
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce3f3803230f4f3d03f43f2
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 12353815397
noncomputable def c2682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c3f200ccc323334fcd3cc8fcc0c30cccf3c0030f0c3f30ffc00f1
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2682t⟩
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  decide +kernel
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 12353823397
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fccf3c3ff000c3c30fcc0c0c
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c3f200cc00f30c8f320c34ccd3f340f2
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 12353895397
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc03c43cc3333ccc3f33ff0f033f3000c3c30f3c3f0c
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f0ccc00f303c3f23fc8f323ff4c3233c8033
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 12353903397
noncomputable def c2685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f33cf000c3c30fcc3ff0
noncomputable def c2685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f200ccc3233f43fd3ff4f32
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2685t⟩
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tl.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tr.values = true := by
  decide +kernel
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 12353919397
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133f4fcc3333cccff33ff0f033f3000c3c30f3c3f0c
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3c3cf003cc0f0c3cff200cccf230c8f320fc8333
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 14110663397
noncomputable def c2687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f4ccc00c0cf0f3c3c31
noncomputable def c2687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce3ff7ffd0fcbcce
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2687t⟩
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tl.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tr.values = true := by
  decide +kernel
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 14133063397
noncomputable def c2688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f430fd3c3f4f03dfc0c400f1fc0f4f3cc0c33033cc3cfc000300c3c033f0fcfc3f3cc
noncomputable def c2688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3f0fcfcff3f00cfcf0fefc3f80f3fffff43ffd3fff7f3fd0cff4f3fd03ff403f2
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2688t⟩
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tl.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tr.values = true := by
  decide +kernel
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 14142663397
noncomputable def c2689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f1f0f4cfd3333ccc00c0cf0f3c3c31
noncomputable def c2689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff3f833ffff43f233f8f3f
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2689t⟩
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tl.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tr.values = true := by
  decide +kernel
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
