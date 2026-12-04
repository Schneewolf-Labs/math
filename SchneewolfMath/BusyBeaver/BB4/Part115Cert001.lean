import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part115
noncomputable def c138M : Machine 4 := unpackMachine4 475513477
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03803c300fc8000e0c03800c1003f430fc000c0303003c040032
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 731513237
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc00e00cb0320fcc0fd03070c1333003030c300cf3330fd
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 731513257
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf300cb032003bcf3
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 731513477
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e303bc0e03040fd00c0c3033f0032
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 5915513217
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0fd33f7cfd03070c100c0c3030040fd
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00f00cc3f3cfcc0cf
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 12315513217
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cc13f040fdf3c3ff000c0c30f0c00c1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3ce0ccc3f3003b00e00c8c323ccb0ce
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 18715513217
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c800e33f7cfd00cb0c103f7c0100c0c3003070fd
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 3483513217
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f403203070c100c0c30c00703d
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 4763513217
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffd00c8cfd03040fd0ff7cf03fc3c3000c0c3033c3ff0
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcfcf383f3333c0cec33800e0cc8f32c0383ce
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 16283513217
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00c800e0fcfc3d00c0c3003040fd
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 17563513217
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc0ef0383f303f403200c0c30030400e
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1179513237
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f40032c0307f3cc0030400fdccf33c0cc0cf33000c000c0303030330f3cc
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f3f0fcc03f3fffc8000ec0fcc3ff2cffc8cff203fcb0ff2f3fc8fff2
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1179513257
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c0f40fd3fc0ccc00c0c3033c0fcc
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f38cf30fcc3f2cff40320cc800e
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1179513477
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203040fd00c8cfc00c0c303cc0ffc
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcceff38f0e303bc0e0c3bf0e
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 2971841577
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303fcf2c3c8cf2003b032c304032c00403000f303c03040f2
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 15771841577
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc0330ffcf2c3c8cf2003b032c304032f00403000f303c03040f2
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 1755985217
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3230c83323cf4c3d0cf40323f040c1330733000c3030c3c003d
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f330cf03fc0fcc3300c0cec33830e003b00ecc3bc03
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 14555985217
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd00c803d0cf4cfdf3c3ff000c3c30fcc00c1
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc33f0cc3f0f38c0303c800e0c38f03
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 23771873217
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc800e3f3403233cbff00307f3000c3c30f3c0ccd
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfffffffcff0fff3ff03ff0fcc333338fce3ccf33f
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 731889257
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380c100c3c300c30ccd
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 731889357
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300010c33f0cf333ff00033f3000c3c30f3c3c0c
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30c38c333ccc0320cc8ccd3034f0d3f3400e
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 731889397
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330c3803330cc0320334ccd3f3400e
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 731889457
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c13304f3c00c3c300cf3f3c
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf00e30cfc32f33403230c800e
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 731889497
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3003bccd00c8c330304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 731897237
noncomputable def c162tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f0c3c033000c3030f0c3330
noncomputable def c162tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030ccc3300ccfc3ff00033c0c
noncomputable def c162tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c162tlll c162tllr
noncomputable def c162tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c0073ccc333ccc0f33fcc
noncomputable def c162tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff073c13f07cc103070c133043c1
noncomputable def c162tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c162tlrl c162tlrr
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c162tll c162tlr
noncomputable def c162trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc3430dc034c0df03730d
noncomputable def c162trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccb0323f37fcd00c8c32
noncomputable def c162trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c162trll c162trlr
noncomputable def c162trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf380cec33830efcc800ec03b30e
noncomputable def c162trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff3330cfc333ccccf3
noncomputable def c162trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c162trrl c162trrr
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tlll_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlll.values = true := by
  decide +kernel
theorem c162tllr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tllr.values = true := by
  decide +kernel
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c162tlll c162tllr (by decide +kernel) c162tlll_closed c162tllr_closed
theorem c162tlrl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlrl.values = true := by
  decide +kernel
theorem c162tlrr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlrr.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c162tlrl c162tlrr (by decide +kernel) c162tlrl_closed c162tlrr_closed
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trll_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trll.values = true := by
  decide +kernel
theorem c162trlr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trlr.values = true := by
  decide +kernel
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c162trll c162trlr (by decide +kernel) c162trll_closed c162trlr_closed
theorem c162trrl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trrl.values = true := by
  decide +kernel
theorem c162trrr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trrr.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c162trrl c162trrr (by decide +kernel) c162trrl_closed c162trrr_closed
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 731897257
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c1c3007cc0100307c001000c0f0303c0300c01
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c0cc8000e0c0cf0032c0c3430cd000c80332
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 731897277
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd00304030df0c340c01000c0f0303c030fc01
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f30c0cf30330c3cfc332000cbc03200cc8000e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 731897337
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30c38c333ccc0320cc8ccd030430d3f3400e
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 731897357
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30400df333fcc0007ff0f033f3000c3c30f3c3f0c
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30c38c333ccc0320cc8ccd0c34f0d3f3400e
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 731897377
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30430df333fcc0007ff0f033f3000c3c30f3c3f0c
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccf0e30ccf330038c0e3f340320cc830e
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 731897437
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0307ffc000400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc00e0c38f3300c8fcdff34ccd3c37f0df334332
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 731897457
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c37fc0100304030dfc0040c01000c0f0303c0f0fc01
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cc3033cc0cc30f300ccbc332cc3340032f00c8000e
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 731897477
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x217cbbda5d485f23f6975177cbbda5d485f35f6aae217cbbdaab85df35f6aae177c8fda5d485f23f6aae177c800058c5df23f6aae013e800018000000000601674800018025f2000163177cbbdaab8
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x217cd7da72d25f35f69cb577cd7da72d5df2ef69cb617c8fda72d25f2ef69cb617cbbda72d25f23f69cb6f95807ed1dcace000fc940000fda20185f35f6975000000032010000ef6a04577c8fda72d
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1614060299732) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2000060e0026000fdd6f958000382caefed57d972bbfb4ef65042fed3bd9410bfb55f650021aafb57400869ded5dbe57aafb57400269ded5d00015f6a104000007ed4dbe57a77b57404bfb4ef65
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcaefed573ec10bfb55cfbcaefed3b3ec04b8003cfbcaee000f3ec10bfb4ecfbcace000120ef95eabebea0021aafafaaf95e9debea000801fafaaf95807ebea0021a77afa80098000eb3
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51602) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62761025) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x355f69de00fd5f69ded0fdaf6abed380018000), (unpackWindows 12 3 5 0x85f2bbe497c8217caee025c0098010be57959c0020000), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1614060299732) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51602) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62761025) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 731897497
noncomputable def c171tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e9bf27c9b0756fc9f26c1d5b807c9b0ba6fc6726c1d5bf19c9b0ba6e000123095b800048c00000000602e93800018004760000602e9b807c9b0
noncomputable def c171tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadd2000f8740000f982010000ce61c453748003e1dba6fc9f1331d5bf27c4cc756e01f1332e9bf19c4cc756fc6713300000003201
noncomputable def c171tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202838152396) c171tlll c171tllr
noncomputable def c171tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13e61ce495bf27c625756fc9f18940003398739256fc671895d5bf19c625256e01f1895d5b807c625ba6fc671896e9bf27c625
noncomputable def c171tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12ace339740ea8f8ce5d4dd2ce33976b74b38ce5d4dd23e33976b748f8ce5d0009c673154007719cc55001dc9f315404a8f8ce5d
noncomputable def c171tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 511045) c171tlrl c171tlrr
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202838152741) c171tll c171tlr
noncomputable def c171trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3aace4f9740ea8f93e5d4dd2ce4f976b74b393e5d03ab3e339753748f93e5d4dd33e33976b74cf8ce5d012b3e33976b748f93e5d
noncomputable def c171trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadd20000e0c007719cae2001dc9f2b89374800038300080001438000000a892add33e4f9740eacf93e5d0022000f9b4002007cae2
noncomputable def c171trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337026231901) c171trll c171trlr
noncomputable def c171trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4dd33e32fcd374b38cbf3add2ce32fcc0eab38cbf34dd23e32fceb748f8cbf34dd2000efceb748003bf3012a000efcc0ea8f8cbf3
noncomputable def c171trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ab3e4efcc0eab393bf34dd33e4efceb74cf93bf303aa3e4efcd374b393bf303ab3e32fcd3748f93bf3add23e4efceb74b393bf3
noncomputable def c171trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986293644275) c171trrl c171trrr
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2281704875) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63002168925) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1c9f38ce007c9f26ce4c7c9cf8c67183e300018000), (unpackWindows 11 3 5 0xeadc95bdd3703aa0254008800eadd29ba40020000), c171t⟩
theorem c171tlll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlll.values = true := by
  decide +kernel
theorem c171tllr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tllr.values = true := by
  decide +kernel
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202838152396) c171tlll c171tllr (by decide +kernel) c171tlll_closed c171tllr_closed
theorem c171tlrl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlrl.values = true := by
  decide +kernel
theorem c171tlrr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlrr.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 511045) c171tlrl c171tlrr (by decide +kernel) c171tlrl_closed c171tlrr_closed
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202838152741) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trll.values = true := by
  decide +kernel
theorem c171trlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trlr.values = true := by
  decide +kernel
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337026231901) c171trll c171trlr (by decide +kernel) c171trll_closed c171trlr_closed
theorem c171trrl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trrl.values = true := by
  decide +kernel
theorem c171trrr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trrr.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986293644275) c171trrl c171trrr (by decide +kernel) c171trrl_closed c171trrr_closed
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2281704875) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63002168925) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 731897537
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00010ff0cfcf3f0ffcf0f03f0ffc3f3000c3c30f3c3f3c
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc0ce0f38f3300380320cc8ccd0f0430d3f3430e
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 731897557
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf30cc800e3334fcd00c830e
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 731897577
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30430df3f3ffc0007ff0f0f3f3000c3c30f3c3f3c
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccfce30ccf33003830e3f340320cc8cce
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 731905217
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc333ccc00e3f340320c3bff00307f3000c3c30f3c0ccd
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 3291913217
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00e30ccccd00c3c300304032
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 4571913217
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc3303c800e303cccd00c80c100c3c30c307032
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 8411913217
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc30f0c380320038c333337ff00307f3000c3c30f3c0fcd
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 10971913217
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc30f0c380320038c333337ff00307f3000c3c30f3c0fcd
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 16091913217
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf334cc100c3c300307cc1
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc33f0c800ec03bc33
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 17371913217
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc330038c33f0fccf200cbc323334030f0c00c1f337cf2
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 22491913217
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc33f0c380320038c333337ff00307f3000c3c30f3c0fcd
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 23771953217
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320304cfd3ff7cf000c3c30fcc3ff0
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fcc330c38cce3f38f33
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 731969257
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f30ff0ffc3c0cf3c03f000c3c3033c33f0
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f73c13f07fc103070c13f33fccc0043c1
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8032c0c8332cff4ffd33f7cfd0ff7ffd
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff30f3b3ce00380cec338c33
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 731969277
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7fcc03070c10f333cc00c3c30f030fcc
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0cec338c333ccbf32c0c8332ccc800e
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 731969457
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380c100c3c300ff0cfd
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 731969477
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccfce30cc30e00c800e3338cfd0ff00c1f3c0030f0c3f30ffc0ffd
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 731977257
noncomputable def c188tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f333fcc00c3c30f033001
noncomputable def c188tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fdc0f70fdcf04fc1ff04cfd
noncomputable def c188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c188tll c188tlr
noncomputable def c188trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038f32fcc800ef0c833200cb03230cb332
noncomputable def c188trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33c3383cecf3bc33
noncomputable def c188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c188trl c188trr
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c188t⟩
theorem c188tll_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tll.values = true := by
  decide +kernel
theorem c188tlr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tlr.values = true := by
  decide +kernel
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c188tll c188tlr (by decide +kernel) c188tll_closed c188tlr_closed
theorem c188trl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188trl.values = true := by
  decide +kernel
theorem c188trr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188trr.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c188trl c188trr (by decide +kernel) c188trl_closed c188trr_closed
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 731977277
noncomputable def c189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f07ccc00c3c30f033fcc
noncomputable def c189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff43fdff04cfdf3f73fd
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c189tll c189tlr
noncomputable def c189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcefcc800ec03b33230cbc320cc8f32
noncomputable def c189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcfc330f3b3ce30cccf3
noncomputable def c189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c189trl c189trr
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c189t⟩
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tll.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tlr.values = true := by
  decide +kernel
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189trl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189trl.values = true := by
  decide +kernel
theorem c189trr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189trr.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c189trl c189trr (by decide +kernel) c189trl_closed c189trr_closed
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 731977457
noncomputable def c190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c010307cfc00c3c30f0f3ffc
noncomputable def c190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff7c3dcf04fc1ff04cfd
noncomputable def c190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c190tll c190tlr
noncomputable def c190trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38f32fcc8332fff4032c0cb332
noncomputable def c190trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c3383cecf38cf3
noncomputable def c190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c190trl c190trr
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c190t⟩
theorem c190tll_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tll.values = true := by
  decide +kernel
theorem c190tlr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tlr.values = true := by
  decide +kernel
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c190tll c190tlr (by decide +kernel) c190tll_closed c190tlr_closed
theorem c190trl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190trl.values = true := by
  decide +kernel
theorem c190trr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190trr.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c190trl c190trr (by decide +kernel) c190trl_closed c190trr_closed
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 731977477
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfcc03ce0c0ccf00e00038300efc03800320c3f403fd0030400303c0c0f0fc03f040f32
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 731985237
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300cf033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f4fc1ff043c13307cc1cf040c1cf33fccf333f0c03330cc0f330c1
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3bc0e0c3b00efcc800e303b332f0c8332c0c8ffdfff403230c8f32
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3ff3b3ce3f3b0cefc380ce0f38c33
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 731985277
noncomputable def c193tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1ea3bcdd7007ae21375caaeb884dd7007ade1375c01ea000dd72aba800375caaeb784dd72abade189c0aaeb79de702abae2779c0aaea01de7000000000180aaea00006000da8000180aaeb09de702abae2189c0
noncomputable def c193tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3d57784ef540068003bd5000f784ef54f558003bd5aaeb0c4278000000032015d56000ef56abacef09e0aaea3bc278007acef09e0aaeb0c4dd7007acef375caaeb3bcdd7007ac31375c01ea3bc278007ac3109e0
noncomputable def c193tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936296912732) c193tlll c193tllr
noncomputable def c193tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x21a48f57000040e5d5c0001038000431038200003bc0e080004ef038200080001038f55c313bd53d573bcef55755cef3bd53d563bcef54003e213bd53d57884ef55755e213bd55d563bcef55755c313bd5
noncomputable def c193tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7783601eb88620baabae21882e01eb78620b807ae27782eaaeb89de0baabade1882e01eb79de0b807ac27782eaaeb09de0b807a807782e00017862078000621881eaaea01de0baabade7782e
noncomputable def c193tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69695518) c193tlrl c193tlrr
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603597843413) c193tll c193tlr
noncomputable def c193trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3d5d0c41138f574ef044e5d5d3bc1138f570ef044e01eb0c216eaabac3085ba5d5c3bc113807acee85ba01ea3ba16eaaba8ee85ba01eb88216eaaba80085ba01eb78216eaabade085baaaeb88216eaabacee85ba
noncomputable def c193trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17558ef0c56000e3bc3158f558ef0c563d5d8861138f575e1844e5d5d7861139757621844e3d5d89dd138f575e7744e5d5d79dd138f57427744e3d5c01dd139757007744e5d5d09dd139757627744e
noncomputable def c193trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603972170830) c193trll c193trlr
noncomputable def c193trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d5601dea8d755c310aa33d5601dea8d755cef0aa35d563bc2a8cf55cef0aa33d570c42a8c0068000aa33d560002a8d7558000aa33d570c43158f55cef0c565d573bc3158003c310c565d570c43158f558ef0aa3
noncomputable def c193trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e218ac3000f89deb0c003de18ac3000f09deb0d755e218aa3000e01deb0c003de77ac35d577862a8d755e277aa33d577862a8d755de77aa35d5709dea8cf55de77aa33d5789dea8cf55e218aa3
noncomputable def c193trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053813078691) c193trrl c193trrr
noncomputable def c193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022299222) c193trl c193trr
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883377594) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xc431786313bde7784ee01de189cef31de7884ef09c3109de03bc00018000), (unpackWindows 7 3 5 0x155d407a800d5d567aac0038000), c193t⟩
theorem c193tlll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlll.values = true := by
  decide +kernel
theorem c193tllr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tllr.values = true := by
  decide +kernel
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936296912732) c193tlll c193tllr (by decide +kernel) c193tlll_closed c193tllr_closed
theorem c193tlrl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlrl.values = true := by
  decide +kernel
theorem c193tlrr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlrr.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69695518) c193tlrl c193tlrr (by decide +kernel) c193tlrl_closed c193tlrr_closed
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603597843413) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193trll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trll.values = true := by
  decide +kernel
theorem c193trlr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trlr.values = true := by
  decide +kernel
theorem c193trl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603972170830) c193trll c193trlr (by decide +kernel) c193trll_closed c193trlr_closed
theorem c193trrl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trrl.values = true := by
  decide +kernel
theorem c193trrr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trrr.values = true := by
  decide +kernel
theorem c193trr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053813078691) c193trrl c193trrr (by decide +kernel) c193trrl_closed c193trrr_closed
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022299222) c193trl c193trr (by decide +kernel) c193trl_closed c193trr_closed
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883377594) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 731985337
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce30ccf330cc800e33f4ffd00c830e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 731985357
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3df333fcc0307ff0f033f3000c3c30f3c3f0c
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce30ccf33003830e3ff40320cc80ce
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 731985377
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133f7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce30ccf33303830e00c83320038f0e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 731985437
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f7ffc0307cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330ccfceff38f33fc3830e3c38c0e0cc800ef0383ce
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 731985457
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33d0c3f400c1fc0f7fc3d3ccc0f0fc000c0f0303f0c0fcfc
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c330cfccfcce00f38303303038330e000c80f3200038f0ce
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 731985477
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc33f3fc038300e3c03803ce03cc830fd000c8f0fc000c0f03000304000e
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 731985537
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f38c3333cc00e33f40320cc80ce
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 731985557
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff330cccf300380320cc83ce33f7ffc0307c3c00c3c30f3f0ffd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 731985577
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133f7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccfce30ccf330c38cce00c833200383ce
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 8411993217
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30ccf330038ffd00c830e0307cf0ffc033000c3c30fcc0cfd
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 16091993217
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc00e30cccfd00c3c300304032
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 17371993217
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc333ccccce003830e3f38ffd0304cfdf3c0030f0c3f30ffc0032
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 18651993217
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff003bcfd00c80c100c3c3033f4c33
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 3611841357
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00e30cc0f200cb032c3c80c1cc04f01c00403003330cc0c070c1
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 4891841357
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0038c3303c8032c0cb0f203073013c070cc00c00cc0c070c1
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 16411841357
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c00ccc330301
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e30cc0f2c304032c0cb0f2
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1051897437
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ffc00043fc03f0cfcf3f0ffc
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0d3037c0d0c37f0d
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc30e00c83320038c33
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1051985437
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03043fc03f0cfcf3f0ffc
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef0383323ff7ffd00c800e
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cffcefc383ce3f38c33
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 6171841577
noncomputable def c212tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f03f000c00f0c3c33f0
noncomputable def c212tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07ffc0ff33fc3ff00c1
noncomputable def c212tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c212tlll c212tllr
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec038ff20fcb3f2ffc8f320ccb33230cbfc100cb032f0cbf32
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c212tll c212tlr
noncomputable def c212trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3b0ce0f3bf0e0c3b30e3c380ce
noncomputable def c212trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fccfc33ff3803330cc333
noncomputable def c212trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c212trll c212trlr
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tlll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlll.values = true := by
  decide +kernel
theorem c212tllr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tllr.values = true := by
  decide +kernel
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c212tlll c212tllr (by decide +kernel) c212tlll_closed c212tllr_closed
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trll.values = true := by
  decide +kernel
theorem c212trlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trlr.values = true := by
  decide +kernel
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c212trll c212trlr (by decide +kernel) c212trll_closed c212trlr_closed
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 15131841577
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3333fccce003830e30cc0c100cbf3c00c3c3c03f03f2
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 92689437
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3003830e0f340c1033403200f0cf03fc033000c0c303cc033c
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 92705437
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3003830e00c80cd0f343320cf0ff000f0f3000c0c3033c00c1
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 92713437
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ff000f033c03c0cf000c0c303cc03f0
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c0ce0f383030cc800e03343cd00c830e
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 92769437
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0cf000c0c303cc03f0
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c380ce0f3833203f43fd00c800e
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 92777437
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c100f033c0304cf000c0c303cc0ff0
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0ce0f3800e0ff40320cc830e
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 92785437
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380320cc83f20ff4ffd03f4cfdf3f7ffd
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030ff0ef03830e3c383ce
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 7772641497
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c833c1000c80cc10030430c10f304003c303c0ccf000cc00030300c0cc3030cc00c3c
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c00c30033c3c033333830030cc0cc30e33038030e300383c320ccc8000e03038c0ce
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 20572641497
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc800c10c3040fc1000f00f3c000c0c03000fc0c0fc
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc0cc30cf0f303f00f38300303cc8000e3003800c3
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 21852641497
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c8fc100c83c1c304cc1cf0733cc0f033cc3c0030c0c333000f00c1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fccc303fc0c3300cf03c30c0ce0c3b30e0038332ccc8f32c03b0ce
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 14364689217
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f00383cd00c830e0304cf03fc033000c0c303cc00cd
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 14364705217
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f00380320cc830e0334ff00304f3000c0c3033c03cd
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 14364713217
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0038303030c0cd00c0c300304032
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 14364769217
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc00c10f04cf000c0c303cc03f0
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f380c300fc30e00c833200380ce
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 14364777217
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c103f4cf000c0c303cc0ff0
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc0ce0cc800e0c383ce
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 8412641237
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04f0c0304cc1ccc30f000c30300cc0c0c
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcc3b0ce03cf00e30c8f32003830e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 21212641237
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100c8cc13c300c10f043f0cfc333000c3030c3c0c0c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ffc3383cecf3830ecc3800e0cc8f32c0380ce
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 22492641237
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100c80c133043c1c3c0c0c00c3030ccc0f0c
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0cec3380f3c03830e0cc8f32003b30e
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 732665297
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cf033c0c800e03cf0cdc3040cdf03003030c0c0c0304032
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 732689297
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33043c0c003073ff0cf3c333f00c0333f30cccc03f3000cc00030cc0c33c300ccc330f0
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf330ccccf33300cc030e03c38cc33000380032030c8c3cd03334cccd33f340c0e
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 732689437
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c800e0c383cd3cf00c13334fcd
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 732705437
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f300c8ccd3f3400e3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 732745437
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e303bc0e0304cfd00c3c3030f0032
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 732769437
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300c800e33f7ffc0307cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 732777437
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130f0f3c0307cf000c3c30fcc3ff0
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c380ce0f383320ff4ffd00c800e
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 732785437
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc30e0f383323ff403200380c130f0f3cf3c0030f0c3f30ffc0cfd
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 8412641477
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320304032f0c833c00c033030f0f3c
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03ccccf0f3c00ef3c8ff2ffc830e
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 21212641477
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8032f0c83fc00c0c3c3cf00c1
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0f333fccceffc800e0c38fce
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 732689497
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f333cc00ef334032f0cc0c13cf3f3cf0f0030f0c0c3c0cf0ccd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part115
