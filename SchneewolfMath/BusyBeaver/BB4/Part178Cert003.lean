import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c139M : Machine 4 := unpackMachine4 175501377
noncomputable def c139tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c7c031003c4fccc000c3c0cc0f333fccc
noncomputable def c139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf7c03d30cf7fcf1fc3c43cf13f3c4c03d
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c139tll c139tlr
noncomputable def c139trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf8033e0ccf8f03e3cccbf3320c0fbf03e
noncomputable def c139trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff30c3cc33f30cf0c33c00ff0030c30ff0c3
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c139t⟩
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tll.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlr.values = true := by
  decide +kernel
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trl.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trr.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 175517377
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c3cc300cf8f3320c0f8f00330cf400f1300f43ccc000c3c0ccf00c73032
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3f00), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 175365397
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c30330fbc03cc0c0f1c3c70cc00c00ccc0c4c32
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 175413437
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1a878003ac000010eea651a898000c9c015a3ac3a80ad400079940000000060113c80001800001dac06000002bba994
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x560328100275876ba0ad400002810000000ca040098d5dae8015a01abb60056abaaed8015b0eabb60009f55dae8
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744103544780) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xadb561d5552b6c000d554adb0d5d5552b6dd5755540002bb584d000bd5774d4002d61dd352b5001d60f400043b584d
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15b0ed6d0c0568075b43015aaed6d0c002f6b068e6a0a0000e08002800068e000a3ac1a380568000403
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1823616284773) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685104437) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x561deaba35761daabb500ebdac075843aa575401a80018000), (unpackWindows 5 3 5 0x3513015a56a00028000), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744103544780) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1823616284773) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685104437) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 175429437
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c700df3f303103c40fcc3f0c3c00c3c30f0f0cfc
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc0330f833ef334c32f0cb33e
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 175493437
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3f4c3230fb0f1fff303103c4cfd
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1455365557
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc70f133c7cf1c3f303100c303003f00f1
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfef00cc3e3fc7ff130cbc3e
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 2735365557
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfef00cc3effc4c3233fb3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 5295365557
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403100c00fcc3f3031
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003f00ccfeffc4c3230fbcfe
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 10415365557
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfef00fc3effc4c3230f8cfe
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 11695365557
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f100c703100c00fcc3f00f1
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc03003f00f000f00330f8cfef3f8c03
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 18095365557
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfef00cc3effc4c3233fb3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 23215365557
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfef00cc3effc4c3233fb3f1c3c43f1c0c403003f30fc03c4ff1
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 1455365577
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0c800f103fc43ffc33ff3cffcf00c433fc30ff3c3fc303f0003003fc3c03cf03f00ffc
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3cf3c3fcf3c33c3ffe3c00c33cf0cff8fff20c0f80ff20cfc8f3f20ffc80ffe
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 5295365577
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ad00000a057261df7cc8649877df3200029df7aac00000000600ab400077946490001de501161df7cc8
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa00016396828000382920a0000e0a2c93ef9db10000000ca04008bef9db1dae4fbe76c64c93ef9db1
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1727650595457) c153tll c153tlr
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x45803be57e3b580ef95f96d603be57e2c9000763f6498000247f6b9000763f002277dd95e4c9000040364b677dd7980558000403047677dd79805580efba28b2403bee8a4c900efba25cb677dd799726000091f
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66017430) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3bee03bc0038000), (unpackWindows 17 3 5 0x325b5cb608ee4c94592dae400459262e4c04592dae3b580ab649055a00028000), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1727650595457) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66017430) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 7855365577
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54e32815a0a0000e080003eecac42ad00000a040000003281000acacaab00029df7aac0000000060000032a71802ad0001de50000564cac4
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8b2b2657002277dd95c05580004030157265647c055dd9591f000159562580003ef589600017654e08002800058e000aca9d63805580efba2
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77157250) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xefbdd95932acac8077beecac98ca9c0038000), (unpackWindows 4 3 5 0x15655a00028000), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77157250) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 11695365577
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca040043f7f7f42ad00000a040029dfbbac000000006000007dfb1802ad0001de500043e9f7f4
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15603bf688002fdfb58e0000fdde258002800058e0010fa63b240043f6cee15a0a0000e080029dfb58e
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66466433) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1b66100c055800040300014c4900c08e9df4fe20001bfbf68808e9dfbfb2023bf7efec808efdf4fe2
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x157bfbe9bc05580efa6f01574fbe9bc0089dfb65f000a77d30bc002fdf4c2f0000fdb311c008fdfb65f
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65636631) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88014242) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3f7f7d3ff7ecefdbe98fbe877d37f7d3ef01defdb00038000), (unpackWindows 5 3 5 0xab2ad000200028000), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66466433) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65636631) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88014242) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 16815365577
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c4fffcffff3f0fc000c3c0fc3c3f03ffc
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fbf03e3c3fbf3f2cc0cbf0323cfc8303e
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00ffffe3c00c3ffe3cffbf3fe03ff8fffe
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf3ff3c3fff0ff0cffff3ff
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 18095365577
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffe0fffbf3f2cc0c8f3f20c0fbfffcf00c43ffc000c3c0fc3fff000f1
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffffffff3cffff3ff0fffcf0fffc3fff003ffff8f003fc0fc33ff
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 20655365577
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330323cfcbc031003c40ff10cff00ffc000c00ff0f03f03ffc
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc33ff3cffc3fff0fff8f0030c0f833fe03ff8f0ff
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 23215365577
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff0c0f80ffe3c00c00f1cc0c83ffc000c3c0fcf00c4f3f2
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 175373597
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f100370fc00c003c03f3031
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0c330c8c3ef00f0c3
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 175381597
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c403100c00fcc3f3031
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc03c334c3230f83c3
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 175389597
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c00fcc3f00f1
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc0300f8c3e300c3c3
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 175413597
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x945603b33a0055e6ccce894560053320ab953367c48ae54cd9f1005580ecce82ae4ccd9f10000333679400019b33280ab9000779400000000600ab400077948ae4001de522b933367c4
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10ccd98f4abd333663d2af4001d8f5728d999b2d5ca20a66cb62bd000763d5ca27666cb62b90000a1d000a7666cb400000032812ad00000a062b9000028100016664a04002d999b2d
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548499795176) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ca203b1798002e6cc5e65c8a0000e0a2b902998d95a0a0000e08002800058e8ae566663662b91d998d92ae566663662bd533663d00114cd98f4abd533663d2ae47666364ab902998d9
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x94579b3f52e5158000953945603bf52e515d336933015603bf52c055e6cfd4b9456ccda4ce51580079330156ccda4cc00066cf4035ca200517980558000403015603bf48c055d336933
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1591527392742) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2387250210365) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x14cd9993b334cd999b0014cd9803b00038000), (unpackWindows 8 3 5 0x8ae455c9728ca2b015655a00028000), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548499795176) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1591527392742) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2387250210365) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 175437597
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c40cdc33703100c00fcc3f00f1
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0cf03f00c303cc0ff03
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 175469597
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3cf0cfc3f00cc3230f83c303f40f1c3c70fc00c00fcc0c70fd
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 175517597
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3cf0cfc3f00cc3230f83c303f40f1c3c70fc00c00fcc0c70fd
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 175573257
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c653366446318ecd9910006533664403194cd99100063b36644000000006000003b36614015603bb2800c63b36644
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7766cb62b900077158ae40002874000000328164560053320ab400002818ae40000a04ab40007715
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723759258824) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x63180a663658c61dd98d903180a663640061dd98d963227766cb40c88299b2d63220a66cb40c61dd98d9
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6456000254c05580004036456001e4ed8c880ee5e65c8a0000e08002800058e032203b97998c880145e6
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1546859316098) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53852609325) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x14c9dd9002803b80038000), (unpackWindows 11 3 5 0x115c98c8819163180630006322b015655a00028000), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723759258824) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1546859316098) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53852609325) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 175573297
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1edb495d7c1000a79774d4000495d7c12b50001e456b9400002810000000ca06b9400079156da0792bb61edb4bba8540020792bb6005680f2ea0000000006000004bba814b57203cba80ad40000281
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b681e5db6bb3da03cacac0081e5db6bb572000100db679e4a6f6015a000100c0f680f2b2b6daa000327b2828000382000a0001a3ad0b00f25756daa797759410b00f25756a0a0000e080079e4a6f6
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2120371698377) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1e5d01e479280038000), (unpackWindows 14 3 5 0x2d5cbdb66daadb4000836cf001f67b40f680adae5056a00028000), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2120371698377) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 175573337
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ad90de1d30ab65b7874c2ad8ede1d326b63b7874c2ad90de1d3005580f0da00157bc3b6c00003b78714000000006000006f0e18000010de1c51935ef0edb0
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e1dbc2d5b27876f0b4ab400078159ae8001e0566ba0000b1d9ae80000a04000000328164d603c37419358016dd02ad00000a0400061c3281
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660291282764) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001638002ef0e58e9ad80b6e78568280003825d0a0000e08ab61e1b9e19ad8786e784ab661db9e15b26786f0b56c982dbc2d9ad9876e784ab602db9e1
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19358007a4364d6000296d935c37863b01576de18ed935db7863b0156ede18ed935bb7863b5b2603c17b96c980165ee0156000100c055c37863b
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1566034683374) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702659629) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb6cf0de1dbb6f10de1dbc001601e1bc380038000), (unpackWindows 9 3 5 0x4d745b2735b0ab6326b015655a00028000), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660291282764) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1566034683374) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702659629) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 175573357
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66ce2812ad0001e054ab400002810000000ca04000360328100014cd9c5005580f0ca00000000060000059b018000010cd9c50055e6d4cc8
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55800040301579b3650c002d9b058e000b0cd9ae8002d3366ba2ae54cda8d56828000382000a7866cb4002da99b2d2ae50cda8d4002800058e
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107796501) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d4c9e19a66d0cdb36a59b001e19b340038000), (unpackWindows 4 3 5 0x15655a00028000), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107796501) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 175573377
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19358016ed02ad00000a067963bfa74c9e596ee9d30b963bfa74c64d603c3b40b9643ba74c9e590ee9d300003bfa7140000000060000043ba714015603c3a80b965bba74c
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27961e1d9e92e580b767a72c9e9dfd65cb260b774b4002e9dfd652e5878767a66ba0000b1d000a78774b4ab400078150000000ca0400069c72819ae8001e0572c99e1dd2d
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661269111425) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5cff4efb264f3fd3bec805cf74efb2000bdd3b278002ff4ec9e64f3dd3bec8000774e3820001fd38e0968280003822e59a77e7a679669df9e95d0a0000e08002800058e
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x64d6001e90d9358000a5b64f36ee98ec05cbbfa63b64f2efe98ec05cc3ba63b64f30ee98ef2c9ff4ecfecb2600597db2c9f74ecfe0156000100c05cdbba63b
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490064565750) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2720327916009) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xd3be0b74f0ebbfab7750ee800b00f0fe9ddd380038000), (unpackWindows 11 3 5 0xc9e405ccd74cb273cb0b96326b015655a00028000), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661269111425) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490064565750) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2720327916009) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 175573397
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbbb6f0b400443738352ad0001e05400000032810001386ca040029e1bc2d01576ddb7400006e70da001570ddb7400005b78714000000006000004378714015603c3680ab40000281
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55c373a4301576dce90c0558000403021bbb6e788002ee705ee0001bc3900d6828000382000a0001638aba1e1bb4d00110de1ae40045b786b92ae9bb6ed340869e1b9e2
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1169635381) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xddb6786edbc4378b6ed0ddadb9c373dce003c00038000), (unpackWindows 5 3 5 0xab2ad000200028000), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1169635381) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 175573437
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400055c32810023b56eb800089e5bae02b500000a0405680f2da0015aadab7600002b78894000000006000006eae18000012de2250056cb6add8
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15aadd6cec056cb75b3b000a0001a38002eeae68e015a000100cadb6d5b5552b6c796d5540002b75745000bb56f0d40029e5bc3500012dd5d15a828000382
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744103115029) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xf2ded5b96eaadd40796eae96d4ada80038000), (unpackWindows 4 3 5 0x15a56a00028000), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744103115029) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 175573457
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ad6d3366c46b5aecd9b10006d3366c4035b4cd9b10006bb366c4000000006000003b36694015603bb2800d6bb366c4
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7766cb62b900077158ae4000287400000032816c560053320ab400002818ae40000a04ab40007715
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861198212296) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5a0a66365ad69dd98d9035a0a663640069dd98d96b627766cb40d88299b2d6b620a66cb40d69dd98d9
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c56000254c05580004036c56001e4edad880ee5e65c8a0000e08002800058e036203b9799ad880145e6
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1546859316098) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58147576621) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x14c9dd9002803b80038000), (unpackWindows 11 3 5 0x115c9ad881b16b5a06b4006b62b015655a00028000), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861198212296) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1546859316098) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58147576621) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 175573477
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ad0001e0540029e1bc2d2ad00000a0400000032810001360ca0405580f0da001570ddb7400004378794000000006000006e6c18000016de1e50055db76dd0
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1570dce8cc055db73a33001e786e788007eedb9e20156000100d6828000382000a0001638aba1e1bb4d00010dcd8f40005b7363d2ae9bb6ed34002ee6c58e
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787332141) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x376d9e1bb6ed0ddadb9c37301e1b9b00038000), (unpackWindows 4 3 5 0x15655a00028000), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787332141) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 175573497
noncomputable def c176tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15b252b340056a94acd00022a52b3400004b36894000000006000002b2e1800000acda25005680f2ca0
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa565d14002a959b35000a7966cd400065c32810022792b340ad400002810000000ca04ad40007915
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2358553808) c176tll c176tlr
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22796696c008a959a5b0023256696c056a959a3b000aacb9a380568000403015b25668eda8280003820468792959411a00f256504692529594ada294a5650468a529594ada494a5652b687929594002800068e
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76912453) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xf2cc95952b203c95971e4a9294a5280038000), (unpackWindows 5 3 5 0x11015a56a00028000), c176t⟩
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tll.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2358553808) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76912453) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 175573557
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29e59b35000aa566cf400066d12812b500000a0400000032812b50001e454057a94acd0015f252b3400004b36894000000006000002b36894015a03cb2800579e4acd0
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15f256696c0579e59a5b000b2cd9f180568000403015ea56696da828000382000a0001a38afa1e4a5652be8a529594afa494a5652be803c9594002ab367c6
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748002109) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x79664aca959966cacd80791e4a9294a5280038000), (unpackWindows 5 3 5 0xaf015a56a00028000), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748002109) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 175573597
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55ef0cdf0a4d603c37429358016dd09ae96de1f326ba43787cc2ae96de1f3005580f0dd09ae8cde1f3005580f0da02ae8cde1f3000043787940000000060000033787940001bc33680aba43787cc
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xabe337863d5d260b6f0b4004337863d000a786f0b4002e19bc2d5d27866f0b57499e1bc2d9ae8001e054ab400078152ae8001e05400000032812ad00000a066ba00002810001866ca066ba0000b1d
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2831976287728) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800058e5a0a0000e0974280003822ae80b6e784aba1e1b9e19ae8786e7866ba02db9e12ae9866e784abe5b7863d9af96de18f66be437863d00110de18f4abe437863d00116de18f66ba619b9e1
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29358000a5b0157bc3f94e935ef0fe53a4d76de28ce935c378a3301576de28ce9358007a43a4d6cde28cc0006f0f4030156cde28cd74980165ee5d27bc317b974980f05ee0156000100c055c378a33
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787531246) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2662396823101) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb6cf0de19bb6f10de19bc001601e1bc300038000), (unpackWindows 8 3 5 0x9ae855d1749d26b015655a00028000), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2831976287728) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787531246) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2662396823101) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 175589217
noncomputable def c179tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12966cf40029d99b2d0000c966cf400066c728100000000600ab400002810000000ca04ab40007615
noncomputable def c179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5a0a0000e080f84a529652d61294a5940f8325296503e003b25940f81d929652d60764a594b583252965
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749050709) c179tll c179tlr
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16b296616c05ab25985b001f296616c0079d9985b016b294b3080558000403001ec96616c05ab252cc2001e764b308007b252cc2000b2cdaa78002800058e0000ccd9e580004b36796015603b3288007ca52cc2
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78865282) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x252cb2593b332cda52932523b2403b00038000), (unpackWindows 6 3 5 0x5a800f015655a00028000), c179t⟩
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tll.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlr.values = true := by
  decide +kernel
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749050709) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78865282) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 175597217
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c30330fbc03cc0c0cdc3340f100c3031c3c4c32
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 175653237
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303e3c00c3ffd003c7c0fdcc0c803cc03f30000c000c0f3f000333c031
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 175653337
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fdf00c400f1033c4fff0000c00f303cfc00fcc
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0cf0033cf0c303ef3ff43ffdcc0c83f3e
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0x3c3f00), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 175653377
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fd003c40cf1f03f40fcc000c0f3f03ffc3c031
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0cf0033cf0c303e0fff7303203cc83f3e
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0x3c3f00), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 175653437
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff03ffc0cff0f3fcfcff3f03c3c3f0f3f0000c3f030fcfc3f0fc
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8f0033fff7fffdcc0c8f0fdfc3f400f1ffff3c031f03f43ffd
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 2) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 175653457
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e3c00c33fd0fff73032f00c400f1000c0f3f003ff3c0fd
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 2) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1455661217
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c3030c0c4cf1
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfef00cc3e03f70fd30cbc3e
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 175677217
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c330fbc03cf0c0fdc3f40f100c3031c3c4c32
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 4015685217
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cf2f3cb03ec3c703200c303103c4c32
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03303cccf3ffbffec3f83fecff8c03
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 7855685377
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf032003c83032003c40032cc0c8300c300c4c00c000c0000cf0033c031
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc03cf00f0c00cf0030c03cc0fef03f8303e03fc8003e003f830fe
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xf0fc300), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 7855685397
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc03f00c00303fb0fec00cc3203c70f100c4030003300cc0c4c3e
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 7855685557
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3fbc03f0f8c3230f80fe33c40f1c3c703c00c003cc0c7cf1
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 14255741217
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab400002810000000ca040fac6318e803eb68c63a00faead18e85bea000e3a00fa80718e8000000006010fa800018003eb1d5a3600fa8e318e8
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ade01c7554000463ab3d000168eacf56878003d55000b1d5acb4ab4007ab3d00011d58a040006ad661501563d5b2840558e3ab3d
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95208065) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2af201ea7680005ad379600011d4de58002ead69b25a0a0000e08002800058e001f18c7554007da31d55001fab47554ab40007796
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f68eab3cab7807aacf001e38eab3c007c63aacf0156000100d6878000a9f000b18ea768002da3a9da01563d4df98007ead6acf
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686008794) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2028150101) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a3a8c7438e803d4756d5adab46d18c6311c6201c40018000), (unpackWindows 7 3 5 0x55bd687800f015655a00028000), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95208065) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686008794) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2028150101) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 14255749217
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f833ef334c32f0cb0f1c03703100c3c3003c4ccd
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc03330fcc3c3f8cfe3cfbf3e03fbcfe
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 20655685397
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcf03fc0c303c3fbc03cc0cc3ec3c4c32c0c403003330cc03c40fe
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1455845337
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cff0f8c3230fbc0333c40f1c3c400c00c3030c0c7cf1
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 1455845537
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf1c3c003c00c303003c3031
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33fcfef00fc0f30fbc3e3fc7ff130c8cfe
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 2735893217
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cff0f8c3230fbc03f3c70f133c703100c303003c400d
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 2735973217
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00f0c3c00f1
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cff00fc0f033ccfe00f4c3230fbcfe
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 7855861217
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033cf0033033f3032c33343ccd0c0f8c30dc03c4030df00c400300ccc0f330003c40ccd
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3c3f0cc00), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
