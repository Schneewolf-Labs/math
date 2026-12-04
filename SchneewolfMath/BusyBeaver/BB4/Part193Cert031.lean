import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c3137M : Machine 4 := unpackMachine4 10296319437
noncomputable def c3137t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c0f3e0cf3cfffd033c4f0fd00fc83cfc3fcf030fcfffc00030fc0c3f3f03c0f000f1
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3137t⟩
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 2) c3137t.values = true := by
  decide +kernel
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 11585919437
noncomputable def c3138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc7ffc03c7cfcfcf0cfc3ff3ff0f3c03f0fcc0030f0c033003c3c3c
noncomputable def c3138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0030c0fffdf3f4ffd0fc8c0f
noncomputable def c3138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3138tl c3138tr
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3138t⟩
theorem c3138tl_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tl.values = true := by
  decide +kernel
theorem c3138tr_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tr.values = true := by
  decide +kernel
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3138tl c3138tr (by decide +kernel) c3138tl_closed c3138tr_closed
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 11905919437
noncomputable def c3139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdfff3cfc3ff00f1fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c3139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3ff0f0c3cf0f0f3c00f303c003fff43f20c0fc0f
noncomputable def c3139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3139tl c3139tr
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3139t⟩
theorem c3139tl_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139tl.values = true := by
  decide +kernel
theorem c3139tr_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139tr.values = true := by
  decide +kernel
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3139tl c3139tr (by decide +kernel) c3139tl_closed c3139tr_closed
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 11969919437
noncomputable def c3140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f403103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c3140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0030c0c0f23ff7ffd0fc8c0f
noncomputable def c3140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3140tl c3140tr
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3140t⟩
theorem c3140tl_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tl.values = true := by
  decide +kernel
theorem c3140tr_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tr.values = true := by
  decide +kernel
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3140tl c3140tr (by decide +kernel) c3140tl_closed c3140tr_closed
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 12033919437
noncomputable def c3141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c3141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f103f4ffcfcf0cfcf3f3ffc
noncomputable def c3141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3141tll c3141tlr
noncomputable def c3141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc80030c0c0320ff4ffdfff4332
noncomputable def c3141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c3141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3141trl c3141trr
noncomputable def c3141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3141tl c3141tr
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3141t⟩
theorem c3141tll_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tll.values = true := by
  decide +kernel
theorem c3141tlr_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tlr.values = true := by
  decide +kernel
theorem c3141tl_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3141tll c3141tlr (by decide +kernel) c3141tll_closed c3141tlr_closed
theorem c3141trl_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141trl.values = true := by
  decide +kernel
theorem c3141trr_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141trr.values = true := by
  decide +kernel
theorem c3141tr_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3141trl c3141trr (by decide +kernel) c3141trl_closed c3141trr_closed
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3141tl c3141tr (by decide +kernel) c3141tl_closed c3141tr_closed
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 12353919437
noncomputable def c3142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff40f13ff3ffc33f4cfcf0f3f3cf3c0030f0c3f30ffc3cfc
noncomputable def c3142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0330ccc3f23cc8cf23fc8c0f
noncomputable def c3142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3142tl c3142tr
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3142t⟩
theorem c3142tl_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142tl.values = true := by
  decide +kernel
theorem c3142tr_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142tr.values = true := by
  decide +kernel
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3142tl c3142tr (by decide +kernel) c3142tl_closed c3142tr_closed
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 12545919437
noncomputable def c3143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03c43f13ff0cfcf3f3ffcf0f3cf0ffc3f3000c3c3003c3f3c
noncomputable def c3143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcffc3c30f3c3c3cf303c333003c3f23ff7ffd00cfc0f
noncomputable def c3143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3143tl c3143tr
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3143t⟩
theorem c3143tl_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143tl.values = true := by
  decide +kernel
theorem c3143tr_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143tr.values = true := by
  decide +kernel
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3143tl c3143tr (by decide +kernel) c3143tl_closed c3143tr_closed
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 12609919437
noncomputable def c3144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdfff3cfc3ff00f1fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c3144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3ff0f0c3cf0f0f3c00f303c033fff43f20ccfc0f
noncomputable def c3144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3144tl c3144tr
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3144t⟩
theorem c3144tl_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144tl.values = true := by
  decide +kernel
theorem c3144tr_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144tr.values = true := by
  decide +kernel
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3144tl c3144tr (by decide +kernel) c3144tl_closed c3144tr_closed
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 12673919437
noncomputable def c3145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdfff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c3145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0330ccc0f23ff7ffd0fc8c0f
noncomputable def c3145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3145tl c3145tr
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3145t⟩
theorem c3145tl_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145tl.values = true := by
  decide +kernel
theorem c3145tr_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145tr.values = true := by
  decide +kernel
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3145tl c3145tr (by decide +kernel) c3145tl_closed c3145tr_closed
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 14081919437
noncomputable def c3146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3f43f20fffcfc03c7c3c00c3c3033f0cfd
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3146t⟩
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  decide +kernel
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 15361919437
noncomputable def c3147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcfd0fc83ff33f00f100c3c30f0f0cfd
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3147t⟩
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  decide +kernel
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 16654719437
noncomputable def c3148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f133f7cfd33f3cfc00c3c30f0f00f1
noncomputable def c3148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff333bccecfc8ff2ffcb03f
noncomputable def c3148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3148tl c3148tr
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3148t⟩
theorem c3148tl_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tl.values = true := by
  decide +kernel
theorem c3148tr_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tr.values = true := by
  decide +kernel
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3148tl c3148tr (by decide +kernel) c3148tl_closed c3148tr_closed
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 16670719437
noncomputable def c3149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf233f7cfd33c8cfc00c3c30f0f00f1
noncomputable def c3149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3f333bcce0cfff3f
noncomputable def c3149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3149tl c3149tr
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3149t⟩
theorem c3149tl_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149tl.values = true := by
  decide +kernel
theorem c3149tr_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149tr.values = true := by
  decide +kernel
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3149tl c3149tr (by decide +kernel) c3149tl_closed c3149tr_closed
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 16677119437
noncomputable def c3150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe0fc8cfe0ffc0f133f7c3c00c3c3033f3cfd
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3150t⟩
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150t.values = true := by
  decide +kernel
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 16680319437
noncomputable def c3151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f4cfc00c3c30f0f3c31
noncomputable def c3151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c3151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3151tl c3151tr
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3151t⟩
theorem c3151tl_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tl.values = true := by
  decide +kernel
theorem c3151tr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tr.values = true := by
  decide +kernel
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3151tl c3151tr (by decide +kernel) c3151tl_closed c3151tr_closed
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 16683519437
noncomputable def c3152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33f83f2f0fbcfef3f40f133f7c3c00c3c3033f3c32
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3152t⟩
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  decide +kernel
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 16686719437
noncomputable def c3153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f83f233fbc3ff3f40f133f7c3c00c3c3033f3c32
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3153t⟩
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153t.values = true := by
  decide +kernel
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 16693119437
noncomputable def c3154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c3154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe33f7cfd0fcbcfe
noncomputable def c3154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3154tl c3154tr
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3154t⟩
theorem c3154tl_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154tl.values = true := by
  decide +kernel
theorem c3154tr_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154tr.values = true := by
  decide +kernel
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3154tl c3154tr (by decide +kernel) c3154tl_closed c3154tr_closed
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 16699519437
noncomputable def c3155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe0fc8cfef3f8ffe
noncomputable def c3155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3155tl c3155tr
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3155t⟩
theorem c3155tl_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tl.values = true := by
  decide +kernel
theorem c3155tr_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tr.values = true := by
  decide +kernel
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3155tl c3155tr (by decide +kernel) c3155tl_closed c3155tr_closed
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 16702719437
noncomputable def c3156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe0fc8cfe0ffc0f133f7c3c00c3c3033f3cfd
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3156t⟩
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156t.values = true := by
  decide +kernel
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 18305919437
noncomputable def c3157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff00fc3ff3ffcfd03c4cfdf0f0030f0c0c3c33f03f2
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3157t⟩
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  decide +kernel
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 18369919437
noncomputable def c3158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f4cfc00c3c30f0f00f1
noncomputable def c3158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff00cc3ff0fccff
noncomputable def c3158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3158tl c3158tr
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3158t⟩
theorem c3158tl_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tl.values = true := by
  decide +kernel
theorem c3158tr_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tr.values = true := by
  decide +kernel
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3158tl c3158tr (by decide +kernel) c3158tl_closed c3158tr_closed
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 18753919437
noncomputable def c3159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3ffc3233f7cfd33f0030f0c3c3c03c43f2
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3159t⟩
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159t.values = true := by
  decide +kernel
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 18945919437
noncomputable def c3160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3ffcfd03c4cfd33f0030f0c3c3cf3f03f2
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3160t⟩
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160t.values = true := by
  decide +kernel
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 19009919437
noncomputable def c3161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff3f40f133f7c3c00c3c3033f03f2
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3161t⟩
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161t.values = true := by
  decide +kernel
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 20481919437
noncomputable def c3162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c3162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcfd03c43f133f43f2
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3162t⟩
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tl.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tr.values = true := by
  decide +kernel
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 21825919437
noncomputable def c3163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c3163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3c30ffcfff3ff7ffd33f7cfd0ff43f2
noncomputable def c3163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3163tl c3163tr
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3163t⟩
theorem c3163tl_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163tl.values = true := by
  decide +kernel
theorem c3163tr_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163tr.values = true := by
  decide +kernel
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3163tl c3163tr (by decide +kernel) c3163tl_closed c3163tr_closed
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 21889919437
noncomputable def c3164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c3164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0f0c3ff3fffffdf3f43fd3ff43f2
noncomputable def c3164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3164tl c3164tr
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3164t⟩
theorem c3164tl_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tl.values = true := by
  decide +kernel
theorem c3164tr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tr.values = true := by
  decide +kernel
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3164tl c3164tr (by decide +kernel) c3164tl_closed c3164tr_closed
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 22017919437
noncomputable def c3165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c3165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fc3ff3ffc3f20ff4ffdfff43c3
noncomputable def c3165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3165tl c3165tr
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3165t⟩
theorem c3165tl_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tl.values = true := by
  decide +kernel
theorem c3165tr_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tr.values = true := by
  decide +kernel
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3165tl c3165tr (by decide +kernel) c3165tl_closed c3165tr_closed
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 22145919437
noncomputable def c3166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcfcf0cfcf3f3cf0ffc033000c3c30fcc3c3c
noncomputable def c3166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3f20f0c3ff0ff4ffd0fc4cfdf3f7ffd
noncomputable def c3166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3166tl c3166tr
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3166t⟩
theorem c3166tl_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tl.values = true := by
  decide +kernel
theorem c3166tr_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tr.values = true := by
  decide +kernel
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3166tl c3166tr (by decide +kernel) c3166tl_closed c3166tr_closed
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 22209919437
noncomputable def c3167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfc3cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c3167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3c303c83f20ffc3fd3ff4cfd03c43f1f3f7ffd
noncomputable def c3167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c3167tl c3167tr
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3167t⟩
theorem c3167tl_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tl.values = true := by
  decide +kernel
theorem c3167tr_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tr.values = true := by
  decide +kernel
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c3167tl c3167tr (by decide +kernel) c3167tl_closed c3167tr_closed
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 22273919437
noncomputable def c3168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc3ff3ffc3fc3c3c00c3c3033c0cfc
noncomputable def c3168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3c30ffcffffff4332f3f43fd3ff43f2
noncomputable def c3168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3168tl c3168tr
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3168t⟩
theorem c3168tl_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tl.values = true := by
  decide +kernel
theorem c3168tr_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tr.values = true := by
  decide +kernel
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3168tl c3168tr (by decide +kernel) c3168tl_closed c3168tr_closed
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 22337919437
noncomputable def c3169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c3169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff0c0c3c30fffffd0fc83fd33f7cfd3ff4003
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3169t⟩
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tl.values = true := by
  decide +kernel
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tr.values = true := by
  decide +kernel
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 22465919437
noncomputable def c3170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffffdf3f43fd3ff43f2
noncomputable def c3170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3170tl c3170tr
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3170t⟩
theorem c3170tl_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tl.values = true := by
  decide +kernel
theorem c3170tr_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tr.values = true := by
  decide +kernel
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3170tl c3170tr (by decide +kernel) c3170tl_closed c3170tr_closed
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 22529919437
noncomputable def c3171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffffdf3f43fd3ff43f2
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3171t⟩
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tl.values = true := by
  decide +kernel
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tr.values = true := by
  decide +kernel
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 22657919437
noncomputable def c3172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c3172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3ffc3f20ff4ffdfff43f3
noncomputable def c3172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3172tl c3172tr
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3172t⟩
theorem c3172tl_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tl.values = true := by
  decide +kernel
theorem c3172tr_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tr.values = true := by
  decide +kernel
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3172tl c3172tr (by decide +kernel) c3172tl_closed c3172tr_closed
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 22785919437
noncomputable def c3173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c300fc3cfc
noncomputable def c3173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffffdf3f43fd3ff43f2
noncomputable def c3173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3173tl c3173tr
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3173t⟩
theorem c3173tl_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tl.values = true := by
  decide +kernel
theorem c3173tr_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tr.values = true := by
  decide +kernel
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3173tl c3173tr (by decide +kernel) c3173tl_closed c3173tr_closed
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 22849919437
noncomputable def c3174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffffdf3f43fd3ff43f2
noncomputable def c3174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3174tl c3174tr
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3174t⟩
theorem c3174tl_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tl.values = true := by
  decide +kernel
theorem c3174tr_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tr.values = true := by
  decide +kernel
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3174tl c3174tr (by decide +kernel) c3174tl_closed c3174tr_closed
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 22913919437
noncomputable def c3175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffffdf3f43fd3ff43f2
noncomputable def c3175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3175tl c3175tr
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3175t⟩
theorem c3175tl_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175tl.values = true := by
  decide +kernel
theorem c3175tr_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175tr.values = true := by
  decide +kernel
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3175tl c3175tr (by decide +kernel) c3175tl_closed c3175tr_closed
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 22977919437
noncomputable def c3176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffffdf3f43fd3ff43f2
noncomputable def c3176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3176tl c3176tr
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3176t⟩
theorem c3176tl_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tl.values = true := by
  decide +kernel
theorem c3176tr_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tr.values = true := by
  decide +kernel
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3176tl c3176tr (by decide +kernel) c3176tl_closed c3176tr_closed
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 23045119437
noncomputable def c3177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c3177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3f3bfcecfffff20f3b3f2f3f43f23fcb3ce
noncomputable def c3177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3177tl c3177tr
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3177t⟩
theorem c3177tl_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177tl.values = true := by
  decide +kernel
theorem c3177tr_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177tr.values = true := by
  decide +kernel
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3177tl c3177tr (by decide +kernel) c3177tl_closed c3177tr_closed
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 23054719437
noncomputable def c3178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0fcbffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c3178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffff380ffffc83ce3f3b0ff
noncomputable def c3178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3178tl c3178tr
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3178t⟩
theorem c3178tl_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tl.values = true := by
  decide +kernel
theorem c3178tr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tr.values = true := by
  decide +kernel
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3178tl c3178tr (by decide +kernel) c3178tl_closed c3178tr_closed
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 23061119437
noncomputable def c3179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0f03c3fcf3f3f0000c3f03003cc3fff0
noncomputable def c3179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc0fce0cffcfffd003c40cf13c3f403f2
noncomputable def c3179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c3179tl c3179tr
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3179t⟩
theorem c3179tl_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179tl.values = true := by
  decide +kernel
theorem c3179tr_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179tr.values = true := by
  decide +kernel
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c3179tl c3179tr (by decide +kernel) c3179tl_closed c3179tr_closed
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 23077119437
noncomputable def c3180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c3c30f0f3cfc
noncomputable def c3180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffef3f43f20ffbffe
noncomputable def c3180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3180tl c3180tr
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3180t⟩
theorem c3180tl_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tl.values = true := by
  decide +kernel
theorem c3180tr_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tr.values = true := by
  decide +kernel
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3180tl c3180tr (by decide +kernel) c3180tl_closed c3180tr_closed
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 23080319437
noncomputable def c3181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe3ff7ffd0fc8ffe
noncomputable def c3181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3181tl c3181tr
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3181t⟩
theorem c3181tl_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181tl.values = true := by
  decide +kernel
theorem c3181tr_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181tr.values = true := by
  decide +kernel
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3181tl c3181tr (by decide +kernel) c3181tl_closed c3181tr_closed
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 23083519437
noncomputable def c3182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c3182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe0fcbc3e33f8ffe
noncomputable def c3182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3182tl c3182tr
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3182t⟩
theorem c3182tl_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tl.values = true := by
  decide +kernel
theorem c3182tr_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tr.values = true := by
  decide +kernel
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3182tl c3182tr (by decide +kernel) c3182tl_closed c3182tr_closed
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 23086719437
noncomputable def c3183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffffe0fc83fe3ff8cff
noncomputable def c3183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3183tl c3183tr
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3183t⟩
theorem c3183tl_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tl.values = true := by
  decide +kernel
theorem c3183tr_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tr.values = true := by
  decide +kernel
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3183tl c3183tr (by decide +kernel) c3183tl_closed c3183tr_closed
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 23093119437
noncomputable def c3184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe33f7cfd0fc8ffe
noncomputable def c3184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3184tl c3184tr
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3184t⟩
theorem c3184tl_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tl.values = true := by
  decide +kernel
theorem c3184tr_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tr.values = true := by
  decide +kernel
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3184tl c3184tr (by decide +kernel) c3184tl_closed c3184tr_closed
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 23096319437
noncomputable def c3185tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x277c80039ac000e000e250003adf58948df2000e6b0078800048c00000000600f148000180ccd20000602f99800048c
noncomputable def c3185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78b56fbd43c6ef6af2f333bbdabcbc01e235bef50f1b806bcbc9df2b7b66b2f998d6fbb4be66d5beed333b806bcbc
noncomputable def c3185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2438650059180) c3185tll c3185tlr
noncomputable def c3185trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x356fa9e00000194e080003ea5382000035bea78078aded5dd0000b7d4a0407880035a5be66000d696f99aded5dd
noncomputable def c3185trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x277cbdab7cf8df201adf3e77c806b7cf8df2f6adf3c003806b7c7ccee35bdb98f1bb56f6e6cceed5bdb98003bdab7c7
noncomputable def c3185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038188213990) c3185trl c3185trr
noncomputable def c3185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3185tl c3185tr
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5bead5bc6b7aded7b5601ac0018000), (unpackWindows 8 3 5 0x9df31be733b9e37be6603c40038000), c3185t⟩
theorem c3185tll_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185tll.values = true := by
  decide +kernel
theorem c3185tlr_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185tlr.values = true := by
  decide +kernel
theorem c3185tl_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2438650059180) c3185tll c3185tlr (by decide +kernel) c3185tll_closed c3185tlr_closed
theorem c3185trl_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185trl.values = true := by
  decide +kernel
theorem c3185trr_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185trr.values = true := by
  decide +kernel
theorem c3185tr_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038188213990) c3185trl c3185trr (by decide +kernel) c3185trl_closed c3185trr_closed
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3185tl c3185tr (by decide +kernel) c3185tl_closed c3185tr_closed
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 23099519437
noncomputable def c3186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c3c30f0f3cfc
noncomputable def c3186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffef3f43f20ffbffe
noncomputable def c3186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3186tl c3186tr
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3186t⟩
theorem c3186tl_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tl.values = true := by
  decide +kernel
theorem c3186tr_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tr.values = true := by
  decide +kernel
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3186tl c3186tr (by decide +kernel) c3186tl_closed c3186tr_closed
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 24705919437
noncomputable def c3187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc3ff3c3cfcf0cfcfcc3cf000c3c300cc3ff0
noncomputable def c3187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3c30ffcfff3ff7ffd03c4cfdf3f43f2
noncomputable def c3187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3187tl c3187tr
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3187t⟩
theorem c3187tl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tl.values = true := by
  decide +kernel
theorem c3187tr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tr.values = true := by
  decide +kernel
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3187tl c3187tr (by decide +kernel) c3187tl_closed c3187tr_closed
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 24769919437
noncomputable def c3188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffc3cf3f3c33f3ff030f3f3000c3c30f3c3c3c
noncomputable def c3188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff0fc83c30ffcffdfff4cfd0cc40f1f3f40f2
noncomputable def c3188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3188tl c3188tr
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3188t⟩
theorem c3188tl_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tl.values = true := by
  decide +kernel
theorem c3188tr_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tr.values = true := by
  decide +kernel
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3188tl c3188tr (by decide +kernel) c3188tl_closed c3188tr_closed
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 24833919437
noncomputable def c3189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0ff000c3c3033c3c3c
noncomputable def c3189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0f0c3ff3ffc33233f7cfd0ff43f2
noncomputable def c3189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3189tl c3189tr
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3189t⟩
theorem c3189tl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tl.values = true := by
  decide +kernel
theorem c3189tr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tr.values = true := by
  decide +kernel
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3189tl c3189tr (by decide +kernel) c3189tl_closed c3189tr_closed
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 25345919437
noncomputable def c3190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff3c3c00c3c300fc0cfc
noncomputable def c3190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f20fc4cfdf3f43f3
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3190t⟩
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tl.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tr.values = true := by
  decide +kernel
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 25409919437
noncomputable def c3191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffc3f233f7cfd0fcc0f13ff3ffc33f0030f0c3c3cf3f03f1
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3191t⟩
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191t.values = true := by
  decide +kernel
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 25473919437
noncomputable def c3192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff0fc8cfdf3f43f3fff3cfc3ff3c3c00c3c3033f00f1
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3192t⟩
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  decide +kernel
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 3870575457
noncomputable def c3193t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3c03403f20cf3800f1000c3c0300c3f0f0f1
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3193t⟩
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 2) c3193t.values = true := by
  decide +kernel
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 7710575457
noncomputable def c3194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7cff00c3f03cfcf30c3cf30000c3c030030c3c3f0
noncomputable def c3194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f00fc833ce0ff38fc0d3f3c4fff13c034ff0d
noncomputable def c3194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c3194tl c3194tr
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3194t⟩
theorem c3194tl_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194tl.values = true := by
  decide +kernel
theorem c3194tr_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194tr.values = true := by
  decide +kernel
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c3194tl c3194tr (by decide +kernel) c3194tl_closed c3194tr_closed
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 8990575457
noncomputable def c3195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc3c0f0f33c3c330000c3c030f30c3cf30
noncomputable def c3195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc40c313f0c43cfc0c0f03c3c0c3f0f031
noncomputable def c3195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c3195tll c3195tlr
noncomputable def c3195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc34f00d3f034f3f1003c4f0f13f3c4fff1
noncomputable def c3195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c3fce00c3c3cce003c803f20c33833ce
noncomputable def c3195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c3195trl c3195trr
noncomputable def c3195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c3195tl c3195tr
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3195t⟩
theorem c3195tll_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195tll.values = true := by
  decide +kernel
theorem c3195tlr_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195tlr.values = true := by
  decide +kernel
theorem c3195tl_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c3195tll c3195tlr (by decide +kernel) c3195tll_closed c3195tlr_closed
theorem c3195trl_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195trl.values = true := by
  decide +kernel
theorem c3195trr_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195trr.values = true := by
  decide +kernel
theorem c3195tr_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c3195trl c3195trr (by decide +kernel) c3195trl_closed c3195trr_closed
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c3195tl c3195tr (by decide +kernel) c3195tl_closed c3195tr_closed
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 16670575457
noncomputable def c3196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc034f0f1fc3c4f00d3c3f3f0fc000c3c0300c3f000f1
noncomputable def c3196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f3f0fcfcff3f0cf38f3ce0cfc8f3f2fcfcbf3ce
noncomputable def c3196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3196tl c3196tr
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3196t⟩
theorem c3196tl_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196tl.values = true := by
  decide +kernel
theorem c3196tr_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196tr.values = true := by
  decide +kernel
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3196tl c3196tr (by decide +kernel) c3196tl_closed c3196tr_closed
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 21790575457
noncomputable def c3197t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc33ce0ff38ff0d3ffc4f00d00fc8f0f10f3f000f1f3fc00030f00c3c3f00c3f00cf1
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3197t⟩
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197t.values = true := by
  decide +kernel
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 23070575457
noncomputable def c3198t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff380f3f00fc8f00d033c833ce3cfc400f13c3c43f3c000c3c0300c3f0fff1
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3198t⟩
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198t.values = true := by
  decide +kernel
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 7742575457
noncomputable def c3199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430fc0f3f3c3f0000c3c03003cc3cff0
noncomputable def c3199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c33fe0fff8ff0d033c4fff13c03403f2
noncomputable def c3199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c3199tl c3199tr
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3199t⟩
theorem c3199tl_closed : every (GhostNGram.checkLocal c3199M c3199S 2) c3199tl.values = true := by
  decide +kernel
theorem c3199tr_closed : every (GhostNGram.checkLocal c3199M c3199S 2) c3199tr.values = true := by
  decide +kernel
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 2) c3199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c3199tl c3199tr (by decide +kernel) c3199tl_closed c3199tr_closed
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 9022575457
noncomputable def c3200t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf0cff83ffe033c8fff13c03403f23c3c40f31003c43f3c000c3c0300c3f0f3f1
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3200t⟩
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 2) c3200t.values = true := by
  decide +kernel
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 16702575457
noncomputable def c3201t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff3c03403f20cff800f1000c3c0300c3f0f0f1
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3201t⟩
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201t.values = true := by
  decide +kernel
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 3854583457
noncomputable def c3202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdf0340f1c0c7c31c3c4cfcf3f0c3c00c0c30f0f0031
noncomputable def c3202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec03fff2cfc8ff23338cf2f3c80f2c334032c3c83f2
noncomputable def c3202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3202tl c3202tr
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3202t⟩
theorem c3202tl_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tl.values = true := by
  decide +kernel
theorem c3202tr_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tr.values = true := by
  decide +kernel
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3202tl c3202tr (by decide +kernel) c3202tl_closed c3202tr_closed
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 16654583457
noncomputable def c3203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300df0340f1c0c7c31c3c4cfcf3f0c3c00c3c30f0f0031
noncomputable def c3203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec0ffff2cfc8ff23338cf2f3c80f2f334c32c3c83f2
noncomputable def c3203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3203tl c3203tr
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3203t⟩
theorem c3203tl_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tl.values = true := by
  decide +kernel
theorem c3203tr_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tr.values = true := by
  decide +kernel
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3203tl c3203tr (by decide +kernel) c3203tl_closed c3203tr_closed
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 1310583457
noncomputable def c3204tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x257adeaa22d916b7aa843a45adeaa1c8916b7aa800245adeaa1a8916b7aa83b645adeaa0ed90005aa86a240016aa1c890005aa83b620001a5000000001806a220001a51c888000694000e000da522d90005aa8
noncomputable def c3204tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6c5a0000a04ed40000281445a0000a062d8d6f56dc72235bd5b70ed8d6f56dc43a35bd5b70003d6f56dc8b6202d5b710e880b56dc43a57adeaa1c895eb7aa83b657adeaa22d95eb7aa83b6202d5b71a88d6f56dc
noncomputable def c3204tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1823581371048) c3204tlll c3204tllr
noncomputable def c3204tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x43915bd6f24ed456f5bc98b515bd6f25d1680b5bc9445a02d6f25b1680b5bc900015bd6f250e400b5bc93b5002d6f262d400b5bc98b500001c55c8700002810000000ca04076800040d43900001c5407680b5bc9
noncomputable def c3204tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1c8716b7455745a5add155a8716b7455445a5add155c87000545501da5add155b1696b7455745a0015155c8756f5bc96c5a0015155d16d6f5bc9445b5bd6f25b16d6f5bc96a1d5bd6f25a870005455
noncomputable def c3204tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31900785609) c3204tlrl c3204tlrr
noncomputable def c3204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1822945182337) c3204tll c3204tlr
noncomputable def c3204trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x445a5ade28807680058a201da5ade28800000653828b515bd5d750e456f575d00017adce090e400b575d3b5002d5d762d400b575d6a1d7add155116deb74556c5b7add155d16deb7455721d7add154ed456f575d
noncomputable def c3204trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1a8896b75368b6200154d800396b7536722200154d9c875eb78a26a2200154d8ed88005536745b7ade289116deb78a26c5b7ade289c8716b78a2745a5ade289a8716b78a201db7ade289a875eb78a2
noncomputable def c3204trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861489490082) c3204trll c3204trlr
noncomputable def c3204trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15baa47e2d45eb78ba43917ade2e90e400058ba3b5000162ea2d400058ba3b517ade2ea2d8deb753672237add4d8ed8deb7536000f7add4d8ed896b75368b625add4d90e896b75366a237add4d90e8deb7536
noncomputable def c3204trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1c8756ea947745b5baa51da8756ea947445b5baa51d0e456ea94701db5baa51db16d6ea9473b515baa51db1680aa947745a02aa51c07680aa9478b5002aa51d0e400aa947445a02aa51e2d456ea947
noncomputable def c3204trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018981689671) c3204trrl c3204trrr
noncomputable def c3204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1960810607926) c3204trl c3204trr
noncomputable def c3204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31908918357) c3204tl c3204tr
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17adcb5bd6f5016a00140018000), (unpackWindows 16 3 5 0x43a316c4ed8b9116a22e439a873a2d6c5a88b4076a1c88b5076a00038000), c3204t⟩
theorem c3204tlll_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204tlll.values = true := by
  decide +kernel
theorem c3204tllr_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204tllr.values = true := by
  decide +kernel
theorem c3204tll_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1823581371048) c3204tlll c3204tllr (by decide +kernel) c3204tlll_closed c3204tllr_closed
theorem c3204tlrl_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204tlrl.values = true := by
  decide +kernel
theorem c3204tlrr_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204tlrr.values = true := by
  decide +kernel
theorem c3204tlr_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31900785609) c3204tlrl c3204tlrr (by decide +kernel) c3204tlrl_closed c3204tlrr_closed
theorem c3204tl_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1822945182337) c3204tll c3204tlr (by decide +kernel) c3204tll_closed c3204tlr_closed
theorem c3204trll_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204trll.values = true := by
  decide +kernel
theorem c3204trlr_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204trlr.values = true := by
  decide +kernel
theorem c3204trl_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861489490082) c3204trll c3204trlr (by decide +kernel) c3204trll_closed c3204trlr_closed
theorem c3204trrl_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204trrl.values = true := by
  decide +kernel
theorem c3204trrr_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204trrr.values = true := by
  decide +kernel
theorem c3204trr_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018981689671) c3204trrl c3204trrr (by decide +kernel) c3204trrl_closed c3204trrr_closed
theorem c3204tr_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1960810607926) c3204trl c3204trr (by decide +kernel) c3204trl_closed c3204trr_closed
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 2) c3204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31908918357) c3204tl c3204tr (by decide +kernel) c3204tl_closed c3204tr_closed
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 2590583457
noncomputable def c3205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df0c40f1c3c7cfc00c3c3c33f3031
noncomputable def c3205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff33830f3c3fff2f3c83f23fc8cce
noncomputable def c3205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3205tl c3205tr
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3205t⟩
theorem c3205tl_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tl.values = true := by
  decide +kernel
theorem c3205tr_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tr.values = true := by
  decide +kernel
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3205tl c3205tr (by decide +kernel) c3205tl_closed c3205tr_closed
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 3870583457
noncomputable def c3206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f203c70f1f037cfcc0c7c3c00c0c3c33f3c31
noncomputable def c3206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcce0c3f30f3fcbff2f3c83f2cfc8cce
noncomputable def c3206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3206tl c3206tr
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3206t⟩
theorem c3206tl_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tl.values = true := by
  decide +kernel
theorem c3206tr_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tr.values = true := by
  decide +kernel
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3206tl c3206tr (by decide +kernel) c3206tl_closed c3206tr_closed
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 7710583457
noncomputable def c3207tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f179597ab101de0001034077dd9240d0000000ca04ef400002817c5e0000a040003243281000f56496f0003b243794000e56496f0ef88000794000000006000005d92180000e000de50ef8b2ec7dc
noncomputable def c3207tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de02b251c077deac9473be2cbd58f8003d59762e3be200158f800032ec91f01df765e288000486538201de0016288ef432ecbc901d602b2f24075deacbc900000194e08003959762e
noncomputable def c3207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136701762225) c3207tl c3207tr
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1565cacbb2f5bb24cbb2f5600ac000ac90c0018000), (unpackWindows 4 3 5 0x3be203bc0038000), c3207t⟩
theorem c3207tl_closed : every (GhostNGram.checkLocal c3207M c3207S 2) c3207tl.values = true := by
  decide +kernel
theorem c3207tr_closed : every (GhostNGram.checkLocal c3207M c3207S 2) c3207tr.values = true := by
  decide +kernel
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 2) c3207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136701762225) c3207tl c3207tr (by decide +kernel) c3207tl_closed c3207tr_closed
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 8990583457
noncomputable def c3208tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf3fc3c0ccf3333cfc0f03c3c000c0303ccc0f33c3c
noncomputable def c3208tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cfccc3f3f0fc0f3f3ff3c0fcf33f3c3fcf030fc
noncomputable def c3208tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c3208tllll c3208tlllr
noncomputable def c3208tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c031ffff00031c00c43ffc0cff333fcfcff33ffc
noncomputable def c3208tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc331ff0c40331c0cc7cc31fc0c40c31c30c4fc31
noncomputable def c3208tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c3208tllrl c3208tllrr
noncomputable def c3208tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261372) c3208tlll c3208tllr
noncomputable def c3208tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c4ff31ffcc400f1c3cc4cf313ccc7f33103cc7cf31
noncomputable def c3208tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f13f3c7fcf100fc70cf13c3c7f0f1033c7ccf1
noncomputable def c3208tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c3208tlrll c3208tlrlr
noncomputable def c3208tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000d3ffc7fff1000370ff13cfc7f3f103fc7cff1
noncomputable def c3208tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0d0f0373c0d3f0370c0d3c037f00d03037cc0d
noncomputable def c3208tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c3208tlrrl c3208tlrrr
noncomputable def c3208tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c3208tlrl c3208tlrr
noncomputable def c3208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c3208tll c3208tlr
noncomputable def c3208trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x337cf0d3fc37ff0dfcc340f0dc0c37c30d3cc370f0d
noncomputable def c3208trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdf3334fccdff3340ccdf0334f0cdfc3370ccd
noncomputable def c3208trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c3208trlll c3208trllr
noncomputable def c3208trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2f3f34ffcdfff340fcdf0f34f3cdfcf370fcd
noncomputable def c3208trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf2f33c83cf2cf3c80cf2f03c8f0f2fc3cb0cf2
noncomputable def c3208trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c3208trlrl c3208trlrr
noncomputable def c3208trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c3208trll c3208trlr
noncomputable def c3208trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcb0ff2f3fc8fff23cfcbf3f200fcb03f2f0fc80ff2
noncomputable def c3208trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ce3f33bfcce0cf383ccecc338f0cefc33b3cce
noncomputable def c3208trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c3208trrll c3208trrlr
noncomputable def c3208trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f00c3f030ff0c3cffcefcf383fcecff3bffce
noncomputable def c3208trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0f0fc3f3f0f3fc3f0f0f3cc3ff30f03c3fcf0f
noncomputable def c3208trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209679) c3208trrrl c3208trrrr
noncomputable def c3208trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c3208trrl c3208trrr
noncomputable def c3208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c3208trl c3208trr
noncomputable def c3208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c3208tl c3208tr
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fcc00), c3208t⟩
theorem c3208tllll_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tllll.values = true := by
  decide +kernel
theorem c3208tlllr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tlllr.values = true := by
  decide +kernel
theorem c3208tlll_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c3208tllll c3208tlllr (by decide +kernel) c3208tllll_closed c3208tlllr_closed
theorem c3208tllrl_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tllrl.values = true := by
  decide +kernel
theorem c3208tllrr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tllrr.values = true := by
  decide +kernel
theorem c3208tllr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c3208tllrl c3208tllrr (by decide +kernel) c3208tllrl_closed c3208tllrr_closed
theorem c3208tll_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261372) c3208tlll c3208tllr (by decide +kernel) c3208tlll_closed c3208tllr_closed
theorem c3208tlrll_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tlrll.values = true := by
  decide +kernel
theorem c3208tlrlr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tlrlr.values = true := by
  decide +kernel
theorem c3208tlrl_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c3208tlrll c3208tlrlr (by decide +kernel) c3208tlrll_closed c3208tlrlr_closed
theorem c3208tlrrl_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tlrrl.values = true := by
  decide +kernel
theorem c3208tlrrr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tlrrr.values = true := by
  decide +kernel
theorem c3208tlrr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c3208tlrrl c3208tlrrr (by decide +kernel) c3208tlrrl_closed c3208tlrrr_closed
theorem c3208tlr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c3208tlrl c3208tlrr (by decide +kernel) c3208tlrl_closed c3208tlrr_closed
theorem c3208tl_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c3208tll c3208tlr (by decide +kernel) c3208tll_closed c3208tlr_closed
theorem c3208trlll_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trlll.values = true := by
  decide +kernel
theorem c3208trllr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trllr.values = true := by
  decide +kernel
theorem c3208trll_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c3208trlll c3208trllr (by decide +kernel) c3208trlll_closed c3208trllr_closed
theorem c3208trlrl_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trlrl.values = true := by
  decide +kernel
theorem c3208trlrr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trlrr.values = true := by
  decide +kernel
theorem c3208trlr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c3208trlrl c3208trlrr (by decide +kernel) c3208trlrl_closed c3208trlrr_closed
theorem c3208trl_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c3208trll c3208trlr (by decide +kernel) c3208trll_closed c3208trlr_closed
theorem c3208trrll_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trrll.values = true := by
  decide +kernel
theorem c3208trrlr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trrlr.values = true := by
  decide +kernel
theorem c3208trrl_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c3208trrll c3208trrlr (by decide +kernel) c3208trrll_closed c3208trrlr_closed
theorem c3208trrrl_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trrrl.values = true := by
  decide +kernel
theorem c3208trrrr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trrrr.values = true := by
  decide +kernel
theorem c3208trrr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209679) c3208trrrl c3208trrrr (by decide +kernel) c3208trrrl_closed c3208trrrr_closed
theorem c3208trr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c3208trrl c3208trrr (by decide +kernel) c3208trrl_closed c3208trrr_closed
theorem c3208tr_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c3208trl c3208trr (by decide +kernel) c3208trl_closed c3208trr_closed
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 2) c3208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c3208tl c3208tr (by decide +kernel) c3208tl_closed c3208tr_closed
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 10270583457
noncomputable def c3209tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x128d1546dc8b63b551b7012895546dc8b620015b722d895546dc8b634551b70003aa8acd00022aa2b3422d8800069400000000600ed88000694000e000da50008ab6acd0
noncomputable def c3209tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da0001035b1680007156c5a0000a062d700002810000000ca062d8ed5b6dc04a3b56db722d8d15b6dc8b62556db70128955b6dc04a3456db70ed40000281
noncomputable def c3209tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79705753308) c3209tlll c3209tllr
noncomputable def c3209tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1246d5bba98b5db56eea4124515bba90490556eea62d7155bba98b5d456eea62d75154ba90491b552ea62d71554ba98b5c0016ea41241554ba904914552ea62d76d54ba9
noncomputable def c3209tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x945a02a9db5b16aa8a76d0024aa291940092b6a4656c5a02a9db6516aa8add16c5aadab74651680aadd10001b566515b1680aadd16c5aaa2b746516ab6add1
noncomputable def c3209tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85301573) c3209tlrl c3209tlrr
noncomputable def c3209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85301533) c3209tll c3209tlr
noncomputable def c3209trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22d8955453604a255514d800395545363b6200154da2d880055363b6255514d807680058a20024aa5e28800000653826c5aada9db6516ab6a76d00014550e080092b778a2
noncomputable def c3209trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b63456d4da2d8d15b5363b62556d4da2d8955b53604a2556d4d8ed8ed545368b63b5514d8128d1545363b6345514da2d8d154536000fb5514d8128ed54536
noncomputable def c3209trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024804150) c3209trll c3209trlr
noncomputable def c3209trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x945aadde2e800051548ca6c5aaa5e2ea516aa978ba6c5aadde2ea51680058ba6c5a02de2e8128ed5b5363b63b56d4da2d8ed5b5366c5a00162ea51680b78ba
noncomputable def c3209trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x945aadaa91c0092b6aa470024aa2a91c076ab6aa476c5aadaa91c076aa8aa476c5aaa2a91db1680aaa470000aa2a87c07680aaa47945a02aa91e516aa8aa47
noncomputable def c3209trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114641098) c3209trrl c3209trrr
noncomputable def c3209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79676421430) c3209trl c3209trr
noncomputable def c3209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548705044333) c3209tl c3209tr
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdab7456caaded54a2a855515b52a8a015400140018000), (unpackWindows 9 3 5 0x1204a316c4ed8ca2d6c5a03b40038000), c3209t⟩
theorem c3209tlll_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tlll.values = true := by
  decide +kernel
theorem c3209tllr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tllr.values = true := by
  decide +kernel
theorem c3209tll_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79705753308) c3209tlll c3209tllr (by decide +kernel) c3209tlll_closed c3209tllr_closed
theorem c3209tlrl_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tlrl.values = true := by
  decide +kernel
theorem c3209tlrr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tlrr.values = true := by
  decide +kernel
theorem c3209tlr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85301573) c3209tlrl c3209tlrr (by decide +kernel) c3209tlrl_closed c3209tlrr_closed
theorem c3209tl_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85301533) c3209tll c3209tlr (by decide +kernel) c3209tll_closed c3209tlr_closed
theorem c3209trll_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trll.values = true := by
  decide +kernel
theorem c3209trlr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trlr.values = true := by
  decide +kernel
theorem c3209trl_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024804150) c3209trll c3209trlr (by decide +kernel) c3209trll_closed c3209trlr_closed
theorem c3209trrl_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trrl.values = true := by
  decide +kernel
theorem c3209trrr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trrr.values = true := by
  decide +kernel
theorem c3209trr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114641098) c3209trrl c3209trrr (by decide +kernel) c3209trrl_closed c3209trrr_closed
theorem c3209tr_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79676421430) c3209trl c3209trr (by decide +kernel) c3209trl_closed c3209trr_closed
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 2) c3209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548705044333) c3209tl c3209tr (by decide +kernel) c3209tl_closed c3209tr_closed
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 14110583457
noncomputable def c3210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfcf3f0c3c00c0cf0f3c3c3c
noncomputable def c3210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340cdc33400df0c40f1c3c7c0d
noncomputable def c3210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c3210tll c3210tlr
noncomputable def c3210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcceffc8cce0cff3f2f3c83f2c3c8fcdff340f233c8ff2
noncomputable def c3210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3210tl c3210tr
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3210t⟩
theorem c3210tll_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210tll.values = true := by
  decide +kernel
theorem c3210tlr_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210tlr.values = true := by
  decide +kernel
theorem c3210tl_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c3210tll c3210tlr (by decide +kernel) c3210tll_closed c3210tlr_closed
theorem c3210tr_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210tr.values = true := by
  decide +kernel
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3210tl c3210tr (by decide +kernel) c3210tl_closed c3210tr_closed
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 16670583457
noncomputable def c3211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f333bcf20fcbccef037c3103c4cfc00c3c3cc0c4cf2
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3211t⟩
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211t.values = true := by
  decide +kernel
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 20510583457
noncomputable def c3212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00d303c7c0f1fc0c7fcfcf00c400f10f3f3f0fc033f030fc000c3f03c3c3f0fcfc
noncomputable def c3212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33ffc33bf3f23c338333f0cfcbf0f200fcbf30d0cc34f30d3c3c8f3f2
noncomputable def c3212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c3212tl c3212tr
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c3212t⟩
theorem c3212tl_closed : every (GhostNGram.checkLocal c3212M c3212S 2) c3212tl.values = true := by
  decide +kernel
theorem c3212tr_closed : every (GhostNGram.checkLocal c3212M c3212S 2) c3212tr.values = true := by
  decide +kernel
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 2) c3212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c3212tl c3212tr (by decide +kernel) c3212tl_closed c3212tr_closed
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 21790583457
noncomputable def c3213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333340ccdc3334c30d00c37030df0c3700f1fc0c400f1cc3f00030fc0f030fcf00c4f00d
noncomputable def c3213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccff333f3ccfff0cef0fc8f0ce0ccff03f2fc3c803f2ff3343ccdcf334fccd3c3c8c3f2
noncomputable def c3213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c3213tl c3213tr
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3213t⟩
theorem c3213tl_closed : every (GhostNGram.checkLocal c3213M c3213S 2) c3213tl.values = true := by
  decide +kernel
theorem c3213tr_closed : every (GhostNGram.checkLocal c3213M c3213S 2) c3213tr.values = true := by
  decide +kernel
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 2) c3213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c3213tl c3213tr (by decide +kernel) c3213tl_closed c3213tr_closed
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 23070583457
noncomputable def c3214tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7aaa339a901eb19ce6a4076800040d6bda0000a04000000328101ea55466a4003c66aac4000f39aab10003800369400000000600ed78000694000ea8aab10ed40000281
noncomputable def c3214tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4e6a89f01da02aa2fc0002a2a89f000f19cd558003ce73556000119aa27ced78005536000e55454d80004d5138200000194e08000455138201da0015e88003aa33556
noncomputable def c3214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32965605801) c3214tl c3214tr
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139ce339aa332aa339aa3352a2a015400140018000), (unpackWindows 4 3 5 0x3b5e03b40038000), c3214t⟩
theorem c3214tl_closed : every (GhostNGram.checkLocal c3214M c3214S 2) c3214tl.values = true := by
  decide +kernel
theorem c3214tr_closed : every (GhostNGram.checkLocal c3214M c3214S 2) c3214tr.values = true := by
  decide +kernel
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 2) c3214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32965605801) c3214tl c3214tr (by decide +kernel) c3214tl_closed c3214tr_closed
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 3886583457
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdf0340f1c0c7c31c3c4cfcf3f0c3c00c0c30f0f0031
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef03fff2cfc8ff233f8cf2f3c80f2c337032c3c83f2
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 16686583457
noncomputable def c3216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300df0340f1c0c7c31c3c4cfcf3f0c3c00c3c30f0f0031
noncomputable def c3216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ffff2cfc8ff233f8cf2f3c80f2f337c32c3c83f2
noncomputable def c3216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3216tl c3216tr
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3216t⟩
theorem c3216tl_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tl.values = true := by
  decide +kernel
theorem c3216tr_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tr.values = true := by
  decide +kernel
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3216tl c3216tr (by decide +kernel) c3216tl_closed c3216tr_closed
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
