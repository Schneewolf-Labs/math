import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c2702M : Machine 4 := unpackMachine4 21327981217
noncomputable def c2702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43fdcfc70f10fc4ff1ffc33f03fc3cf000c0cf00fc00f1
noncomputable def c2702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fff3b03303fcccef338c323ff7ffd3038fce
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2702t⟩
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tl.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tr.values = true := by
  decide +kernel
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 21327989217
noncomputable def c2703t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff303fcc3ff300cc33ce0ff380ff303fc80ffdcc0c83ff0000c033f0003c4300e
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2703t⟩
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703t.values = true := by
  decide +kernel
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 21327997217
noncomputable def c2704t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff03fcc3fce300ccc0ff0c0380ffdcc0c83ff0000c033f0003c433ce
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2704t⟩
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704t.values = true := by
  decide +kernel
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 22607845217
noncomputable def c2705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf100c00f1c3c7cf1
noncomputable def c2705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ffcce303bc0e333b033
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2705t⟩
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tl.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tr.values = true := by
  decide +kernel
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 1036813237
noncomputable def c2706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3cd30380cc00c0cf000300f1
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2706t⟩
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  decide +kernel
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 1036813257
noncomputable def c2707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3cd30380f100c0cf0033000d
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2707t⟩
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  decide +kernel
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 2316813277
noncomputable def c2708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf003330f000c00f033c30cc
noncomputable def c2708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03cccef338033ff3400e0f373cd3f34c0e
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2708t⟩
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  decide +kernel
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 6156813277
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf003330f000c00f033c30cc
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03cccef338033ff3400e0f373cd3f34c0e
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 12556813277
noncomputable def c2710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cf00f00ccc0e333b0330f340f10fc4cf000c00f0033000e
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2710t⟩
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  decide +kernel
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 18956813277
noncomputable def c2711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf003330f000c00f033c30cc
noncomputable def c2711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cf03ff338033c0cc00e3038fcd0f373cdff34cce
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2711t⟩
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tl.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tr.values = true := by
  decide +kernel
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 21516813277
noncomputable def c2712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fccce0038c0e00cc0f10fc4cf000c00f003303cd
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2712t⟩
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  decide +kernel
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 22796813277
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc4cf103c70f1f3c7cf003330f000c00f033c30cc
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0ffccef038cce00cffcd003b3cdffc43cd3f34c0e
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 25356813277
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce333800e0fc43cd30380cc0f30cf000c00f00fc00f1
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff00ff03fc3fccf30fcf0333f3803303ccff3
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 1036813337
noncomputable def c2715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b33303c40cc0f30cf000c03303fc03cd
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2715t⟩
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  decide +kernel
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 1036973357
noncomputable def c2716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f3130c7c310cc700c0330cf000c3030f3c30cc
noncomputable def c2716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cccc2f308c0e3f37fcd33c7cf10f37c02
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2716t⟩
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tl.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tr.values = true := by
  decide +kernel
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 1037133357
noncomputable def c2717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0cf3cdc0343cd330b33103c40cc00c0cf00cc70f1
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2717t⟩
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  decide +kernel
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 1037773357
noncomputable def c2718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43cc00c4331003030c00c0cf03fc00cc
noncomputable def c2718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33f08c0e3008f023308f0e
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2718t⟩
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tl.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tr.values = true := by
  decide +kernel
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 1038573357
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c70cc0cc4f31f3c3c0c00c303033c00cc
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0cccf2f3c8c0e0f34fcdf3c4c0df037fcd
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 1038733357
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43313cc7f31f3c00cc00c303033c30cc
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf2303bc0e3f37fcdf3c7c0d0f34cf2
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 1038893357
noncomputable def c2721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc43313cc40cc00c0cf0f3c30cc
noncomputable def c2721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf20f34fcdff37cf2
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2721t⟩
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tl.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tr.values = true := by
  decide +kernel
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 1039373357
noncomputable def c2722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc3cd33c8ff20f3033100c0cf003300f1
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2722t⟩
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  decide +kernel
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 1039533357
noncomputable def c2723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f34cf2303833100c0cf003300f1
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2723t⟩
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  decide +kernel
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 1037133377
noncomputable def c2724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc30230380f100c0cf003303cd
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2724t⟩
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  decide +kernel
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 1037773377
noncomputable def c2725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b3330f343cc03c4ff000c0cf00330302
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2725t⟩
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  decide +kernel
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 1037933377
noncomputable def c2726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0f3003103c4ff000c033033c00cc
noncomputable def c2726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3ccc0e30083023c08f0e
noncomputable def c2726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2726tl c2726tr
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2726t⟩
theorem c2726tl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tl.values = true := by
  decide +kernel
theorem c2726tr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tr.values = true := by
  decide +kernel
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2726tl c2726tr (by decide +kernel) c2726tl_closed c2726tr_closed
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 1038093377
noncomputable def c2727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38302303b0330f343cc03c4ff000c0cf00330002
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2727t⟩
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  decide +kernel
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 1038573377
noncomputable def c2728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc33230380f100c0cf003303cd
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2728t⟩
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  decide +kernel
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 1038733377
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c40cc00c0cf0f3c30cc
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038f323f37fcd0ccbf32
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 1038893377
noncomputable def c2730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340f10f340cc00c0cf0f3c30cc
noncomputable def c2730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf20cc8f32fccbcf2
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2730t⟩
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tl.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tr.values = true := by
  decide +kernel
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 1039053377
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc332303b0330f300f100c0cf003303cd
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 1039533377
noncomputable def c2732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b3330f343cc03c4ff000c0cf00330332
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2732t⟩
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  decide +kernel
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 1039693377
noncomputable def c2733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf0e0fc8c0ec0cc33203c43cd033003033c0ff00f300f2
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2733t⟩
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  decide +kernel
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 3596813397
noncomputable def c2734tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d54744778158680079d801547447780007000744c000000006000001d11180000a001e6a1587000744c
noncomputable def c2734tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6a88eeaa4002a23baa9016a88eeaa4aac00076a10000000ca040002223281000003cdc56aac00076a1
noncomputable def c2734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977784995296) c2734tll c2734tlr
noncomputable def c2734tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xad5403a311c05500e8c472d5403a311caac00e88bbc36c0000e0c00000e88bbaab003a22eeb5a9d1156e016a74455b8b5a9d1156e000a7445438aac00f3735aab003cdcd4002800050e561a0002c780550000383
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979266804393) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a2203a00038000), (unpackWindows 11 3 5 0x15560aac56b52d6a02d5586d6aa2d5402a80028000), c2734t⟩
theorem c2734tll_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tll.values = true := by
  decide +kernel
theorem c2734tlr_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tlr.values = true := by
  decide +kernel
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977784995296) c2734tll c2734tlr (by decide +kernel) c2734tll_closed c2734tlr_closed
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tr.values = true := by
  decide +kernel
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979266804393) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 16396813397
noncomputable def c2735tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x69d4800072170d69d55e650340004800072170a7520001c85c000015799405000050001d7280000000000c0000006501c3000000072150c00529d55e65034
noncomputable def c2735tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1a84d2153d76829d34854f5da1a74d2153d7682a134854f5da0a74d0001d76869d48854f2170a8522153c85c6a148854f2171a74d0001d768
noncomputable def c2735tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183971188295772) c2735tlll c2735tllr
noncomputable def c2735tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x75d215000000003140400004070c5010000085431404014a3c855e8474d68721579d0014a3c855e7474d68f21579d1d35a3c855e84
noncomputable def c2735tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xd6a154f5d23514a7553d748d4d69d54f5d23514a8553d748d4529d0075d23535a7400073484529d2153cd2135a74854f3484d69d0075d235
noncomputable def c2735tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90834263461153) c2735tlrl c2735tlrr
noncomputable def c2735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1417817710196) c2735tll c2735tlr
noncomputable def c2735trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa74d1c855a3e00014f2152838a74d00001a1e69d340000687800056501ca0e14a8557993504d6a155e64d41000140000283800051c854a0e
noncomputable def c2735trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x14a79941d1f0052800001c0dd35a0000070300001e6501c0ca84d21579a6629d34f21568f9a74d3c855a3e29d34855e6999a84d21579a66
noncomputable def c2735trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 465424609532478) c2735trll c2735trlr
noncomputable def c2735trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d35a00721d5714a8553c8552cd6a154f2154b0052801c8755c529d54f2154b0000001c8552c529d0072154b35a7401c8552cd69d54f2154b
noncomputable def c2735trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2135a3c854f7b74d6872153dee135a1c854f7b74d68f2153dec014a7994217774d6953c8755ca74d2157996b69d34855e65add35a79942177
noncomputable def c2735trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1418764361047) c2735trrl c2735trrr
noncomputable def c2735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22034225451) c2735trl c2735trr
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90835704499521) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x855e55e64f2151c855e6502153d53c80072194070001c0000), (unpackWindows 12 3 6 0x35a8452a135a74529d74d69a84d2a135a74d29d34014a000140000), c2735t⟩
theorem c2735tlll_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tlll.values = true := by
  decide +kernel
theorem c2735tllr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tllr.values = true := by
  decide +kernel
theorem c2735tll_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183971188295772) c2735tlll c2735tllr (by decide +kernel) c2735tlll_closed c2735tllr_closed
theorem c2735tlrl_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tlrl.values = true := by
  decide +kernel
theorem c2735tlrr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tlrr.values = true := by
  decide +kernel
theorem c2735tlr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90834263461153) c2735tlrl c2735tlrr (by decide +kernel) c2735tlrl_closed c2735tlrr_closed
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1417817710196) c2735tll c2735tlr (by decide +kernel) c2735tll_closed c2735tlr_closed
theorem c2735trll_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735trll.values = true := by
  decide +kernel
theorem c2735trlr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735trlr.values = true := by
  decide +kernel
theorem c2735trl_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 465424609532478) c2735trll c2735trlr (by decide +kernel) c2735trll_closed c2735trlr_closed
theorem c2735trrl_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735trrl.values = true := by
  decide +kernel
theorem c2735trrr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735trrr.values = true := by
  decide +kernel
theorem c2735trr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1418764361047) c2735trrl c2735trrr (by decide +kernel) c2735trrl_closed c2735trrr_closed
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22034225451) c2735trl c2735trr (by decide +kernel) c2735trl_closed c2735trr_closed
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90835704499521) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 1036813437
noncomputable def c2736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f303c30f0cf000c0c30f0c003c
noncomputable def c2736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf3cd3038ccdc3c40cdc3343cd
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2736t⟩
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tl.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tr.values = true := by
  decide +kernel
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 1036813457
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3f00f1c3c7cf000c303033c00fc
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038fcd30343cdcf37fcd
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 1036813477
noncomputable def c2738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30330f34c0e03f003033c00f1
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2738t⟩
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  decide +kernel
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 9996813497
noncomputable def c2739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f34c0ec0cc0f100c0cf003f000d
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2739t⟩
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  decide +kernel
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 3596813537
noncomputable def c2740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc4cff1f3fc40ff1003c700f1c3fc400fc30fc3c3f000fc000300c3c330f0c0fc300fc
noncomputable def c2740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cf300ccc0cf3cf3833ceccf3bf3cef0f3703cd30f37000d3ffc7fff100f34300e
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2740t⟩
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tl.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tr.values = true := by
  decide +kernel
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 16396813537
noncomputable def c2741tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f0fc3c003f030fc330f0000c0c0300c3c0f0f0
noncomputable def c2741tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc3cff00ffc00ff0ccfc0f3f0fcfc0cff0
noncomputable def c2741tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c2741tlll c2741tllr
noncomputable def c2741tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff3c0fc00ff300fcfffc0c03c003f0c0fc
noncomputable def c2741tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c400f10c3c4cffcf0ff00ffcc3ff3cffc
noncomputable def c2741tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c2741tlrl c2741tlrr
noncomputable def c2741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2741tll c2741tlr
noncomputable def c2741trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cdcc33403cd30f37fff10ffc73ff13ffc7300d
noncomputable def c2741trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff37cfcd0ff340fcdccf34f3cdfcf34cfcd
noncomputable def c2741trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2741trll c2741trlr
noncomputable def c2741trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3bf3ce0ff3833cefff34300e3c038f3ce
noncomputable def c2741trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffc0ff300cfc033303fcc3ff
noncomputable def c2741trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c2741trrl c2741trrr
noncomputable def c2741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2741trl c2741trr
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2741t⟩
theorem c2741tlll_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741tlll.values = true := by
  decide +kernel
theorem c2741tllr_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741tllr.values = true := by
  decide +kernel
theorem c2741tll_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c2741tlll c2741tllr (by decide +kernel) c2741tlll_closed c2741tllr_closed
theorem c2741tlrl_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741tlrl.values = true := by
  decide +kernel
theorem c2741tlrr_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741tlrr.values = true := by
  decide +kernel
theorem c2741tlr_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c2741tlrl c2741tlrr (by decide +kernel) c2741tlrl_closed c2741tlrr_closed
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2741tll c2741tlr (by decide +kernel) c2741tll_closed c2741tlr_closed
theorem c2741trll_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741trll.values = true := by
  decide +kernel
theorem c2741trlr_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741trlr.values = true := by
  decide +kernel
theorem c2741trl_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2741trll c2741trlr (by decide +kernel) c2741trll_closed c2741trlr_closed
theorem c2741trrl_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741trrl.values = true := by
  decide +kernel
theorem c2741trrr_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741trrr.values = true := by
  decide +kernel
theorem c2741trr_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c2741trrl c2741trrr (by decide +kernel) c2741trrl_closed c2741trrr_closed
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2741trl c2741trr (by decide +kernel) c2741trl_closed c2741trr_closed
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 17676813537
noncomputable def c2742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc73ff1c03f000f103fc4c3f0f0fc330f0000c030f000fc000fc
noncomputable def c2742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0ff3cf3bf3ce300cc300ecc038c3cdfffc403cdf0f3433ce
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2742t⟩
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742tl.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742tr.values = true := by
  decide +kernel
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 1036973577
noncomputable def c2743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3c230380f100c0cf003f03cd
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2743t⟩
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  decide +kernel
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 1037133577
noncomputable def c2744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330f340c20f080f1003403c00c0cf003f00cd
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2744t⟩
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  decide +kernel
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 1037773577
noncomputable def c2745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c383c2303b03303c40fc0ff0cf000c03303fc03cd
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2745t⟩
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  decide +kernel
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 1038093577
noncomputable def c2746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf0e0f08c0ec0cc00203c43cd03f003033c0ff00ff0302
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2746t⟩
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  decide +kernel
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 1038733577
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccd03c4cf1f3c703c03f0cf000c3030f3c30fc
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0ccff2ffc8c0e33cbcf20f34fcdff343f2
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 1039693577
noncomputable def c2748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f343f230383fc00c0cf003f00f1
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2748t⟩
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  decide +kernel
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 3596813597
noncomputable def c2749tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff0f3fc3c3f003fc30ff000fc303f0000c030f0cc3c0c3f0
noncomputable def c2749tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ff003fcc0ff0c3fc000f000fccffc0fff0fffc300fc
noncomputable def c2749tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2749tlll c2749tllr
noncomputable def c2749tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1c3fc7fffc003c700f10fff33ffcc3ff0cffcf3ff0fffc
noncomputable def c2749tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3700cd00f3703cd3ffc7fff1f3fc43ff1cffc7000d
noncomputable def c2749tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c2749tlrl c2749tlrr
noncomputable def c2749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c2749tll c2749tlr
noncomputable def c2749trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ceccf38ffcdfff34300ef3f343fcd03f370fcd33f373fcd
noncomputable def c2749trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fcc00f3c03cc03f33ff3bffcefcf383fcecff38c033
noncomputable def c2749trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2749trll c2749trlr
noncomputable def c2749trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033f3ff33ffcffff333fcfcff3f0fcc0ff3c3fcc3ff3
noncomputable def c2749trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf30f3fc3cf03f3fcfcf
noncomputable def c2749trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245967) c2749trrl c2749trrr
noncomputable def c2749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c2749trl c2749trr
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2749t⟩
theorem c2749tlll_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tlll.values = true := by
  decide +kernel
theorem c2749tllr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tllr.values = true := by
  decide +kernel
theorem c2749tll_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2749tlll c2749tllr (by decide +kernel) c2749tlll_closed c2749tllr_closed
theorem c2749tlrl_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tlrl.values = true := by
  decide +kernel
theorem c2749tlrr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tlrr.values = true := by
  decide +kernel
theorem c2749tlr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c2749tlrl c2749tlrr (by decide +kernel) c2749tlrl_closed c2749tlrr_closed
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c2749tll c2749tlr (by decide +kernel) c2749tll_closed c2749tlr_closed
theorem c2749trll_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749trll.values = true := by
  decide +kernel
theorem c2749trlr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749trlr.values = true := by
  decide +kernel
theorem c2749trl_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2749trll c2749trlr (by decide +kernel) c2749trll_closed c2749trlr_closed
theorem c2749trrl_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749trrl.values = true := by
  decide +kernel
theorem c2749trrr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749trrr.values = true := by
  decide +kernel
theorem c2749trr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245967) c2749trrl c2749trrr (by decide +kernel) c2749trrl_closed c2749trrr_closed
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c2749trl c2749trr (by decide +kernel) c2749trl_closed c2749trr_closed
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 16396813597
noncomputable def c2750tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f0c0fccffc0c03c003f0f0f003fc030f0000c0c030cc3c03ff0
noncomputable def c2750tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33403cdcc3c40ff1cc034cffc003c40ffcc0ff0c3fcc3ff030f1
noncomputable def c2750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c2750tll c2750tlr
noncomputable def c2750trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cc30f30cf383fce300cf3fcd0c0380fcd0cf3733cd33f34f00e
noncomputable def c2750trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc3ff3cffccc0ffccfcc0ff300fccc3f30cfcccff3
noncomputable def c2750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c2750trl c2750trr
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c2750t⟩
theorem c2750tll_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750tll.values = true := by
  decide +kernel
theorem c2750tlr_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750tlr.values = true := by
  decide +kernel
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c2750tll c2750tlr (by decide +kernel) c2750tll_closed c2750tlr_closed
theorem c2750trl_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750trl.values = true := by
  decide +kernel
theorem c2750trr_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750trr.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c2750trl c2750trr (by decide +kernel) c2750trl_closed c2750trr_closed
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 1036981217
noncomputable def c2751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c7cf1f3c003100c303033c00f1
noncomputable def c2751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333008c0ef038fcdc3343cdcf37fcd
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2751t⟩
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  decide +kernel
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 1037141217
noncomputable def c2752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0cf3cd03343cd30080f1c3c403100c0cf0c0c400d
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2752t⟩
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  decide +kernel
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 1037301217
noncomputable def c2753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b033c00b3cd0008c0203370f1003403100c0cf003c43cd
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2753t⟩
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  decide +kernel
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 1037461217
noncomputable def c2754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3cd3008c0e03c400d00c0cf000c40cd
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2754t⟩
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  decide +kernel
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 1037781237
noncomputable def c2755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cd0f34c0200c40f100c0cf0003000d
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2755t⟩
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  decide +kernel
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 1037781257
noncomputable def c2756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cd0f34c0200c40f100c0cf0003000d
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2756t⟩
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  decide +kernel
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 1037781277
noncomputable def c2757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330f3400230080f1003400c00c0cf000c40cd
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2757t⟩
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  decide +kernel
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 1037781337
noncomputable def c2758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cd0f34c0200c40f100c0cf0003000d
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2758t⟩
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  decide +kernel
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 1037781357
noncomputable def c2759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cd0f34c0200c40f100c0cf0003000d
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2759t⟩
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  decide +kernel
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 1037781377
noncomputable def c2760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330f3400230080f1003400c00c0cf000c40cd
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2760t⟩
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  decide +kernel
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 1037781437
noncomputable def c2761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b03303343cd300803103c4cf000c0c3000f000d
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2761t⟩
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  decide +kernel
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 1037781457
noncomputable def c2762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c7c3c00c4c3100f303c00c0cf0f3c0c3c
noncomputable def c2762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cffcd300bc020f373cd00340cdc334fcd
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2762t⟩
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tl.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tr.values = true := by
  decide +kernel
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 1037781477
noncomputable def c2763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cd0f34c0200c40f100c0cf000f000d
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2763t⟩
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  decide +kernel
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 1037781557
noncomputable def c2764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cd0f34c0200c40f100c0cf000f000d
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2764t⟩
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  decide +kernel
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 1037781577
noncomputable def c2765tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd000c400f1033c433f0000c003300c3c0003c
noncomputable def c2765tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc330e300cc00c200f340fcd0c008300e
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c2765t⟩
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tl.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tr.values = true := by
  decide +kernel
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 1037941217
noncomputable def c2766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3cd3008c0e03c400d00c0cf000c40cd
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2766t⟩
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  decide +kernel
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 2318101217
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x340cd3fc43f1cfc7ff103c7cf000c70f000c00f033c30f1
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03fcce3038cce00ccc020038fcd0f373cdff3700e
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 15118101217
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc400dcfc70f10fc4ff100c4cf0f3c00f000c0c30c3c00f1
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf03ff338c0e3338033003bfcd300b3cdc3343cd3f3700e
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 2318261217
noncomputable def c2769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033003c3cd3008c0e03c400d00c0cf000c40cd
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2769t⟩
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  decide +kernel
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 4878261217
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x340cd3fc43f1cfc7ff103c7cf000c70f000c00f033c30f1
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03c033333bccec0cc0023008fcd0f373cdff34c0e
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 8718261217
noncomputable def c2771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033003c3cd3008c0e03c400d00c0cf000c40cd
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2771t⟩
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  decide +kernel
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 11278261217
noncomputable def c2772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3343f1003403100c00f033c00f1
noncomputable def c2772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f033003ccce0008c023038033
noncomputable def c2772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2772tl c2772tr
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2772t⟩
theorem c2772tl_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772tl.values = true := by
  decide +kernel
theorem c2772tr_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772tr.values = true := by
  decide +kernel
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2772tl c2772tr (by decide +kernel) c2772tl_closed c2772tr_closed
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 15118261217
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc03f0f34c0230380f10034cf000c0c3000c40cd
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 21518261217
noncomputable def c2774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cc03f30383cd3008cce00340f10fc4cf000c00f000c40cd
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2774t⟩
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  decide +kernel
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 24078261217
noncomputable def c2775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3308f0203083cd0c340cd30083f10cc40f13fc003003c0cf000c400d
noncomputable def c2775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ffc0ff3f300fc33fcccf0330ccccce3038f0e3f3b0f3
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2775t⟩
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tl.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tr.values = true := by
  decide +kernel
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 1038581217
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303330c8c0e0f340cd33373cd00340f1c3c4cf000c3c3000c700d
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 1038741217
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f1003403100c0cf0f3c3c31
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc32303bfcd0f373cd3f34c32
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 1038901217
noncomputable def c2778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1003403100c0cf0f3c00f1
noncomputable def c2778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc32303bfcd0f373cd3f34c32
noncomputable def c2778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2778tl c2778tr
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2778t⟩
theorem c2778tl_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778tl.values = true := by
  decide +kernel
theorem c2778tr_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778tr.values = true := by
  decide +kernel
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2778tl c2778tr (by decide +kernel) c2778tl_closed c2778tr_closed
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 1039061237
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33303b033cf340cd0f34c32c3c403103c700c00c0cf0333000d
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 1039061257
noncomputable def c2780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33303b033cf340cd0f34c3200340f1c3c4ccc00c0cf000c700d
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2780t⟩
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  decide +kernel
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 1039061337
noncomputable def c2781tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1e50a25a4977829e3c00097601e51925a45d300142896925de1450a25a4977800014000974c0051925a45d300000000000c01429e0096921429e1400096871451925a45d30
noncomputable def c2781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x50a78025d50f545146925d92979451a49764a4a7946925d929794280000789400146925d9290000000031404000000975415014280000789405146925d929
noncomputable def c2781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 354721348977921) c2781tll c2781tlr
noncomputable def c2781trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x51450969129d4001400024a7529e50000929d4051425a44a7579451a45d5194a7946917546500051a45d519405146917546551451a45d5195429e00024f69
noncomputable def c2781trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x51930025a452de14700000903005300000240de3e0000009030146496923179451925a48c5e29e1400001c08000500000c0e29e3c00008099e51925a48c5e
noncomputable def c2781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 533349670341237) c2781trl c2781trr
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357384238571077) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x25a25a489691000240000), (unpackWindows 16 3 6 0x50a79e51951464051929e51e51451450051400050a78f79429450a01428a785000140000), c2781t⟩
theorem c2781tll_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tll.values = true := by
  decide +kernel
theorem c2781tlr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tlr.values = true := by
  decide +kernel
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 354721348977921) c2781tll c2781tlr (by decide +kernel) c2781tll_closed c2781tlr_closed
theorem c2781trl_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781trl.values = true := by
  decide +kernel
theorem c2781trr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781trr.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 533349670341237) c2781trl c2781trr (by decide +kernel) c2781trl_closed c2781trr_closed
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357384238571077) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 1039061357
noncomputable def c2782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033f0ccc3203343cd30380f10034ccc00c0cf000c430d
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2782t⟩
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  decide +kernel
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 1039061437
noncomputable def c2783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700d00c40f1c3c7c3c33f0cf000c3c30f3c3cfc
noncomputable def c2783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033f0cffcd30c8c0e0f373cdc334ccdf334fcd
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2783t⟩
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tl.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tr.values = true := by
  decide +kernel
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 1039061457
noncomputable def c2784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f133f3cfc00c0cf0f3c0031
noncomputable def c2784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc32303b033cf34fcd03370cd0f37fcd
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2784t⟩
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tl.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tr.values = true := by
  decide +kernel
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 1039061477
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d33f3cfc00c0cf0f3c0031
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33303bc0ec0cffcd0f373cd3f34c32
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2785t⟩
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tl.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tr.values = true := by
  decide +kernel
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 1039061557
noncomputable def c2786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cfc330f34c3230380f10034cfc00c0cf000c40cd
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2786t⟩
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  decide +kernel
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 1039381237
noncomputable def c2787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b03303343cd30c803103c400c00c0cf0033000d
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2787t⟩
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  decide +kernel
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 1039381257
noncomputable def c2788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cd0f34c3200c40f100c0cf0033000d
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2788t⟩
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  decide +kernel
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 1039381337
noncomputable def c2789tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c40031003c433f0000c003300c3c000cc
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc330e300cc30320033403cd03f34300e
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c2789t⟩
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tl.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 1039381357
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333fc8c0e30c80cd0f34cf203c40310cc40cc00c0cf00f3000d
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 1039381437
noncomputable def c2791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c3f003103c4c3c00c3c3033c00fc
noncomputable def c2791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc3230383cdc0340cd33373cd
noncomputable def c2791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2791tl c2791tr
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2791t⟩
theorem c2791tl_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tl.values = true := by
  decide +kernel
theorem c2791tr_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tr.values = true := by
  decide +kernel
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2791tl c2791tr (by decide +kernel) c2791tl_closed c2791tr_closed
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 1039381457
noncomputable def c2792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc3230383cd30340cdcf370f1c0c40f1c3f003033c00fc00c400d
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2792t⟩
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  decide +kernel
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 1039381477
noncomputable def c2793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cd0f34c3200c40f100c0cf003f000d
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2793t⟩
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  decide +kernel
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 1039541217
noncomputable def c2794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3cd30c8c0e03c400d00c0cf000c40cd
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2794t⟩
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  decide +kernel
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 2319701217
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc00f30c8c0e033800d033403100c0cf003c43cd
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 15119701217
noncomputable def c2796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303300fcc0e0f34c3203380f10034cf000c0c3000c40cd
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2796t⟩
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  decide +kernel
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 4879861217
noncomputable def c2797tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c2797tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cd3fc7ff1c3c43f1cfc400d
noncomputable def c2797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2797tll c2797tlr
noncomputable def c2797trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f38ccef3383ce0038c0eff3403230c80ce
noncomputable def c2797trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc3cc00f00cf03303cf00f
noncomputable def c2797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2797trl c2797trr
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2797t⟩
theorem c2797tll_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tll.values = true := by
  decide +kernel
theorem c2797tlr_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tlr.values = true := by
  decide +kernel
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2797tll c2797tlr (by decide +kernel) c2797tll_closed c2797tlr_closed
theorem c2797trl_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797trl.values = true := by
  decide +kernel
theorem c2797trr_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797trr.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2797trl c2797trr (by decide +kernel) c2797trl_closed c2797trr_closed
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 8719861217
noncomputable def c2798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc83cd30c830d0fc400d03343313fc00313cc003030c033033c00f1
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcc3f3f3c03c0cfccccfcec0ccf0e3fc8c0e333b0f3
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2798t⟩
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tl.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 11279861217
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c83323cc83cd0c340cd30c83f10cc40f13fc003033c03f000c400d
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcc3f3f3c03c0cf03cf033cccccce3038f0e3f3b0f3
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 21519861217
noncomputable def c2800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c43f10034ff000c0cf00fc0031
noncomputable def c2800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0fc0ffc3fcfce30c8c0e333b033
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2800t⟩
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tl.values = true := by
  decide +kernel
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tr.values = true := by
  decide +kernel
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 24079861217
noncomputable def c2801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3233c800d03343cd00c40f100c0cf00fc03f1
noncomputable def c2801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3f3b0333fc8c0e33383f3
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2801t⟩
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tl.values = true := by
  decide +kernel
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tr.values = true := by
  decide +kernel
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 2316829217
noncomputable def c2802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cec0cc3cd00c0cf003c4c0e
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2802t⟩
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  decide +kernel
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 3596989217
noncomputable def c2803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370f133c7cf1f3c003100c303033c00f1
noncomputable def c2803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033b0cec0ccc0e3f37fcd300bc0e
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2803t⟩
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  decide +kernel
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 3598269217
noncomputable def c2804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e033b03303c43cd00c0cf000c4c02
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2804t⟩
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  decide +kernel
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 3598589217
noncomputable def c2805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdffc4ccdcfc70f10fc4ff100c4cf0f3c00f000c3c30c3c00f1
noncomputable def c2805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00ccccef33b033033b00e303bfcdcf34fcd30cb0ce
noncomputable def c2805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2805tl c2805tr
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2805t⟩
theorem c2805tl_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tl.values = true := by
  decide +kernel
theorem c2805tr_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tr.values = true := by
  decide +kernel
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2805tl c2805tr (by decide +kernel) c2805tl_closed c2805tr_closed
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 3599869217
noncomputable def c2806tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3103c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c2806tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcdffc400d0fc73f13fc40cd
noncomputable def c2806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2806tll c2806tlr
noncomputable def c2806trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3bcce0f3b3ce033b0ce30c800e3038cce
noncomputable def c2806trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc3cc00f00cf03303cf00f
noncomputable def c2806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2806trl c2806trr
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2806t⟩
theorem c2806tll_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tll.values = true := by
  decide +kernel
theorem c2806tlr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tlr.values = true := by
  decide +kernel
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2806tll c2806tlr (by decide +kernel) c2806tll_closed c2806tlr_closed
theorem c2806trl_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806trl.values = true := by
  decide +kernel
theorem c2806trr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806trr.values = true := by
  decide +kernel
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2806trl c2806trr (by decide +kernel) c2806trl_closed c2806trr_closed
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 4876989217
noncomputable def c2807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30380cec0cc3cd00c0cf003c4002
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2807t⟩
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  decide +kernel
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 4878269217
noncomputable def c2808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43cd0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c2808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00ff338033c0cc0cec3380023f37fcd3038cce
noncomputable def c2808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2808tl c2808tr
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2808t⟩
theorem c2808tl_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tl.values = true := by
  decide +kernel
theorem c2808tr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tr.values = true := by
  decide +kernel
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2808tl c2808tr (by decide +kernel) c2808tl_closed c2808tr_closed
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 4878589217
noncomputable def c2809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd3fc43f1cfc7ff103c4cf0f3c00f000c0c30c3c30f1
noncomputable def c2809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00ccccef33b033033800e303bfcdcf34fcd00cb0ce
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2809t⟩
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tl.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tr.values = true := by
  decide +kernel
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 4879869217
noncomputable def c2810tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c2810tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cf34fcdff37ff10fc73f13fc43cd
noncomputable def c2810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2810tll c2810tlr
noncomputable def c2810trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce0f3b3ce3f38cce30380cec33bcce
noncomputable def c2810trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00fc0cc0f3c3cf00f
noncomputable def c2810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2810trl c2810trr
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2810t⟩
theorem c2810tll_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tll.values = true := by
  decide +kernel
theorem c2810tlr_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tlr.values = true := by
  decide +kernel
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2810tll c2810tlr (by decide +kernel) c2810tll_closed c2810tlr_closed
theorem c2810trl_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810trl.values = true := by
  decide +kernel
theorem c2810trr_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810trr.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2810trl c2810trr (by decide +kernel) c2810trl_closed c2810trr_closed
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 9996989217
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f3c003100c303033c3031
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cec33b0333008c0ecf34fcdff37c0e
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 9998269217
noncomputable def c2812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e033b03303c43cd00c0cf000c4c02
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2812t⟩
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  decide +kernel
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 9998589217
noncomputable def c2813tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7cf000c70f000c3c3003c0cf0
noncomputable def c2813tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334ff1ffc43f1f0c40f1c3c73f1
noncomputable def c2813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2813tll c2813tlr
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f033003fccec338cce00ccc0ef0cb00eff343cdcf34fcd30c80ce
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2813t⟩
theorem c2813tll_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tll.values = true := by
  decide +kernel
theorem c2813tlr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tlr.values = true := by
  decide +kernel
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2813tll c2813tlr (by decide +kernel) c2813tll_closed c2813tlr_closed
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 9999869217
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3ce30380cec0cccf20f34c320cc403033c003103c4ff2
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 11277789217
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30380cec0cc3cd00c0cf003c4002
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 11278269217
noncomputable def c2816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc0cc00f3338c0e033803300083f10f34cf000c00f003c4c02
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2816t⟩
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  decide +kernel
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 11279869217
noncomputable def c2817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcce3c380ce3cc8c320cc8c0e0f340f10fc43f000c0cf03fc0032
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c30fcc3f0cf003f0f3cfcf3333f3b03303cf00f
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2817t⟩
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tl.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 15116829217
noncomputable def c2818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd3fc43f1cfc7ff103c4cf0f3c00f000c0c30c3c30f1
noncomputable def c2818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc033333bccec0ccc0e033bfcdcf34fcd003b0ce
noncomputable def c2818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2818tl c2818tr
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2818t⟩
theorem c2818tl_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818tl.values = true := by
  decide +kernel
theorem c2818tr_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818tr.values = true := by
  decide +kernel
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2818tl c2818tr (by decide +kernel) c2818tl_closed c2818tr_closed
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 16396989217
noncomputable def c2819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370f133c7cf1f3c0c3100c303033c00f1
noncomputable def c2819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0cec0ccc0e3f37fcdf00bc0e
noncomputable def c2819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2819tl c2819tr
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2819t⟩
theorem c2819tl_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tl.values = true := by
  decide +kernel
theorem c2819tr_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tr.values = true := by
  decide +kernel
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2819tl c2819tr (by decide +kernel) c2819tl_closed c2819tr_closed
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 16398269217
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03c70f10f34c3100c0cf0f3c3c31
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc0cc03f30fc0ceff37c02303b0ce
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 16398589217
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdffc4ccdcfc70f10fc4ff130c4cf0f3c00f000c3c30c3c00f1
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f00ccccef33b033033b00e303bfcdcf34fcdf0cb0ce
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 17676989217
noncomputable def c2822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3c4cf1f3c7cf000c303033c00f1
noncomputable def c2822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0cec0ccc0e3f37fcd300bc0e
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2822t⟩
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tl.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tr.values = true := by
  decide +kernel
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 17678589217
noncomputable def c2823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd3fc43f1cfc7ff103c4cf0f3c00f000c3c30c3c30f1
noncomputable def c2823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f00ccccef33b033033b00e303bfcdcf34fcd30cb0ce
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2823t⟩
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tl.values = true := by
  decide +kernel
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tr.values = true := by
  decide +kernel
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 24077789217
noncomputable def c2824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c380c20f08c0e3fc00f100c033033c03cd
noncomputable def c2824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03ff0f30f3b033cccf3f3
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2824t⟩
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tl.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tr.values = true := by
  decide +kernel
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 24078269217
noncomputable def c2825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcce3c380ce3f08cc20f08c0e0f340f10fc4cf000c00f03fc00c2
noncomputable def c2825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00ff0f3cfcc3333f3b033cccf03f
noncomputable def c2825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2825tl c2825tr
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2825t⟩
theorem c2825tl_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tl.values = true := by
  decide +kernel
theorem c2825tr_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tr.values = true := by
  decide +kernel
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2825tl c2825tr (by decide +kernel) c2825tl_closed c2825tr_closed
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 24079869217
noncomputable def c2826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230380f233c83f203c43f100c0cf00fc03cd
noncomputable def c2826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ffc0cc3f333383ce3f3803f
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2826t⟩
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tl.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tr.values = true := by
  decide +kernel
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 25356829257
noncomputable def c2827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce333800e03343cd30383cc03c4cf000c00f00fc03f1
noncomputable def c2827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff00ff03fc3fccf30fcf0333f3803303ccff3
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2827t⟩
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tl.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tr.values = true := by
  decide +kernel
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 25356829457
noncomputable def c2828tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0ffc3fc3ff00ff3cf00fc30f000c00f033c33f0
noncomputable def c2828tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdf3343cdcf34ff1ffc43f103c70f1cfc4ccd
noncomputable def c2828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2828tll c2828tlr
noncomputable def c2828trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc0f33f3bfce00cfcce0f3b0ce30380ce333b3ce
noncomputable def c2828trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fcff3ffcc3f333cfcf3cfcc03f
noncomputable def c2828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2828trl c2828trr
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2828t⟩
theorem c2828tll_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tll.values = true := by
  decide +kernel
theorem c2828tlr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tlr.values = true := by
  decide +kernel
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2828tll c2828tlr (by decide +kernel) c2828tll_closed c2828tlr_closed
theorem c2828trl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828trl.values = true := by
  decide +kernel
theorem c2828trr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828trr.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2828trl c2828trr (by decide +kernel) c2828trl_closed c2828trr_closed
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 3596997217
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1f3c70f133c43f100c4cf0f3c00f000c3030c3c00f1
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc0cfcce00cf00ff038c023038fcd0f373cdff34cce
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 3598597217
noncomputable def c2830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc400dcfc70f10fc4ff100c4cf0f3c00f000c3c30c3c00f1
noncomputable def c2830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc0cfcce00cf00f303bfcd30cb3cdf3343cd3f34cce
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2830t⟩
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tl.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tr.values = true := by
  decide +kernel
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 4876997217
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43cd0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00cf033c03cc0e33380023f37fcd003bcce
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 4878277217
noncomputable def c2832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43cd0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c2832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00cf033c03cc0e33380023f37fcd003bcce
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2832t⟩
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  decide +kernel
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 4878597217
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd3fc43f1cfc7ff103c4cf0f3c00f000c0c30c3c30f1
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf003c033c0cf00f333800e303bfcdcf34fcd00cbcce
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 4879877217
noncomputable def c2834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c2834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f34ff1c3c43f1cfc7ff1
noncomputable def c2834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2834tll c2834tlr
noncomputable def c2834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f38fceff38cce0038c0e033bcce
noncomputable def c2834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f03cf0f3003c0cf
noncomputable def c2834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2834trl c2834trr
noncomputable def c2834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2834tl c2834tr
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2834t⟩
theorem c2834tll_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tll.values = true := by
  decide +kernel
theorem c2834tlr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tlr.values = true := by
  decide +kernel
theorem c2834tl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2834tll c2834tlr (by decide +kernel) c2834tll_closed c2834tlr_closed
theorem c2834trl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834trl.values = true := by
  decide +kernel
theorem c2834trr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834trr.values = true := by
  decide +kernel
theorem c2834tr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2834trl c2834trr (by decide +kernel) c2834trl_closed c2834trr_closed
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2834tl c2834tr (by decide +kernel) c2834tl_closed c2834tr_closed
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 9999077217
noncomputable def c2835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f033ccf2303b03303c4c0d00c0cf00cc43cd
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2835t⟩
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  decide +kernel
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 11277797217
noncomputable def c2836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfc3cf033cccf3f330383cd0c08ff000c0cf003c4f0e
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2836t⟩
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  decide +kernel
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 11278277217
noncomputable def c2837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383020008c023c080f10fc4cf000c00f03fc03cd
noncomputable def c2837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cfc03f30fc33f0f3cfcf0333f38033cccc00f
noncomputable def c2837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2837tl c2837tr
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2837t⟩
theorem c2837tl_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tl.values = true := by
  decide +kernel
theorem c2837tr_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tr.values = true := by
  decide +kernel
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2837tl c2837tr (by decide +kernel) c2837tl_closed c2837tr_closed
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 11279877217
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e30c83323cc80f10fc43f000c0cf03fc03cd
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33f0f3cfcf3333f3b03303cf00f
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 16396837217
noncomputable def c2839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0ec0ccc0d00c0cf003c43cd
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2839t⟩
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  decide +kernel
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 17676837217
noncomputable def c2840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff303b03303c403033c03cd
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2840t⟩
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  decide +kernel
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
