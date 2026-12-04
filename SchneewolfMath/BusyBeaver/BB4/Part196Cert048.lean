import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c3687M : Machine 4 := unpackMachine4 15477471217
noncomputable def c3687tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf9ac74f40005db191d7a8e000f284077800050d0000000ca0400035b1281000156c6474003e6ad8e8000156b63200005dad8c801df56de2a0000000018051d000006000778f358a801df76de2a0003b6ed8e8
noncomputable def c3687tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xed6c5e5dea38000403000e000de5c07d55b76c60024dbb5b1807d0f356c601f576ddb18ef536edbb63bd401e6a78ef566adbb600000194e08077d5ad54501df76b5514ef500003820000d894e0800966ad6c6
noncomputable def c3687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 997137725) c3687tl c3687tr
noncomputable def c3687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e6edbd5b71e6ad6c5b76e6adbb5b56b40018000), (unpackWindows 5 3 5 0xef3bd4f51c0038000), c3687t⟩
theorem c3687tl_closed : every (GhostNGram.checkLocal c3687M c3687S 2) c3687tl.values = true := by
  decide +kernel
theorem c3687tr_closed : every (GhostNGram.checkLocal c3687M c3687S 2) c3687tr.values = true := by
  decide +kernel
theorem c3687t_closed : every (GhostNGram.checkLocal c3687M c3687S 2) c3687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 997137725) c3687tl c3687tr (by decide +kernel) c3687tl_closed c3687tr_closed
noncomputable def c3687 : VerifiedNonhalting4 := ⟨c3687M,
  GhostNGram.check_neverHalts c3687M c3687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3687t_closed)⟩
noncomputable def c3688M : Machine 4 := unpackMachine4 15480671217
noncomputable def c3688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff373cd3f37ccdffc7c0d0f373f1f3c43f1c3c4030c0c00f133c4ff1
noncomputable def c3688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffcc033ffbffe33fc3fe03fb0feffc83f2cfc8ff2c0fb3fe
noncomputable def c3688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3688tl c3688tr
noncomputable def c3688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3688t⟩
theorem c3688tl_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688tl.values = true := by
  decide +kernel
theorem c3688tr_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688tr.values = true := by
  decide +kernel
theorem c3688t_closed : every (GhostNGram.checkLocal c3688M c3688S 1) c3688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3688tl c3688tr (by decide +kernel) c3688tl_closed c3688tr_closed
noncomputable def c3688 : VerifiedNonhalting4 := ⟨c3688M,
  GhostNGram.check_neverHalts c3688M c3688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3688t_closed)⟩
noncomputable def c3689M : Machine 4 := unpackMachine4 15483871217
noncomputable def c3689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f3c83f2c0cbccdff34cf2f3c70f133c7c3100c303003c7c0d
noncomputable def c3689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffffe300ccffcffbcfe0ffb0feffcb03e33f8ffe
noncomputable def c3689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3689tl c3689tr
noncomputable def c3689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3689t⟩
theorem c3689tl_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689tl.values = true := by
  decide +kernel
theorem c3689tr_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689tr.values = true := by
  decide +kernel
theorem c3689t_closed : every (GhostNGram.checkLocal c3689M c3689S 1) c3689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3689tl c3689tr (by decide +kernel) c3689tl_closed c3689tr_closed
noncomputable def c3689 : VerifiedNonhalting4 := ⟨c3689M,
  GhostNGram.check_neverHalts c3689M c3689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3689t_closed)⟩
noncomputable def c3690M : Machine 4 := unpackMachine4 15554271217
noncomputable def c3690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3fcbff2300f0320fcb0f100c00f1f0373f2
noncomputable def c3690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3690t⟩
theorem c3690t_closed : every (GhostNGram.checkLocal c3690M c3690S 1) c3690t.values = true := by
  decide +kernel
noncomputable def c3690 : VerifiedNonhalting4 := ⟨c3690M,
  GhostNGram.check_neverHalts c3690M c3690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3690t_closed)⟩
noncomputable def c3691M : Machine 4 := unpackMachine4 15618271217
noncomputable def c3691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc00fff2000cc03cfcb0320fcb0f100c00f1f034ff2
noncomputable def c3691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3691t⟩
theorem c3691t_closed : every (GhostNGram.checkLocal c3691M c3691S 1) c3691t.values = true := by
  decide +kernel
noncomputable def c3691 : VerifiedNonhalting4 := ⟨c3691M,
  GhostNGram.check_neverHalts c3691M c3691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3691t_closed)⟩
noncomputable def c3692M : Machine 4 := unpackMachine4 15746271237
noncomputable def c3692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fc8c03c0cb0f1f03700c00c000c03c43f2
noncomputable def c3692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3692t⟩
theorem c3692t_closed : every (GhostNGram.checkLocal c3692M c3692S 1) c3692t.values = true := by
  decide +kernel
noncomputable def c3692 : VerifiedNonhalting4 := ⟨c3692M,
  GhostNGram.check_neverHalts c3692M c3692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3692t_closed)⟩
noncomputable def c3693M : Machine 4 := unpackMachine4 15746271277
noncomputable def c3693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff300ccff3fc83f2cfcbff200cb0f1f03700c00c000c03c7032
noncomputable def c3693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3693t⟩
theorem c3693t_closed : every (GhostNGram.checkLocal c3693M c3693S 1) c3693t.values = true := by
  decide +kernel
noncomputable def c3693 : VerifiedNonhalting4 := ⟨c3693M,
  GhostNGram.check_neverHalts c3693M c3693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3693t_closed)⟩
noncomputable def c3694M : Machine 4 := unpackMachine4 15746271477
noncomputable def c3694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203c70f1f034c3c00c003cc0f3c3c
noncomputable def c3694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300fc0333fcff2f0c83f2cfcbff2
noncomputable def c3694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3694tl c3694tr
noncomputable def c3694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3694t⟩
theorem c3694tl_closed : every (GhostNGram.checkLocal c3694M c3694S 1) c3694tl.values = true := by
  decide +kernel
theorem c3694tr_closed : every (GhostNGram.checkLocal c3694M c3694S 1) c3694tr.values = true := by
  decide +kernel
theorem c3694t_closed : every (GhostNGram.checkLocal c3694M c3694S 1) c3694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3694tl c3694tr (by decide +kernel) c3694tl_closed c3694tr_closed
noncomputable def c3694 : VerifiedNonhalting4 := ⟨c3694M,
  GhostNGram.check_neverHalts c3694M c3694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3694t_closed)⟩
noncomputable def c3695M : Machine 4 := unpackMachine4 15746271497
noncomputable def c3695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fc8c03c0cb0f1f03703c00c003c03c43f2
noncomputable def c3695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3695t⟩
theorem c3695t_closed : every (GhostNGram.checkLocal c3695M c3695S 1) c3695t.values = true := by
  decide +kernel
noncomputable def c3695 : VerifiedNonhalting4 := ⟨c3695M,
  GhostNGram.check_neverHalts c3695M c3695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3695t_closed)⟩
noncomputable def c3696M : Machine 4 := unpackMachine4 15810271217
noncomputable def c3696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff300ccff3fc83f2cfcbff200cb00df0370f100c00f10037032
noncomputable def c3696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3696t⟩
theorem c3696t_closed : every (GhostNGram.checkLocal c3696M c3696S 1) c3696t.values = true := by
  decide +kernel
noncomputable def c3696 : VerifiedNonhalting4 := ⟨c3696M,
  GhostNGram.check_neverHalts c3696M c3696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3696t_closed)⟩
noncomputable def c3697M : Machine 4 := unpackMachine4 15877471217
noncomputable def c3697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc03bff20038c03cfcb0320fcb0f100c00f1f034ff2
noncomputable def c3697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3697t⟩
theorem c3697t_closed : every (GhostNGram.checkLocal c3697M c3697S 1) c3697t.values = true := by
  decide +kernel
noncomputable def c3697 : VerifiedNonhalting4 := ⟨c3697M,
  GhostNGram.check_neverHalts c3697M c3697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3697t_closed)⟩
noncomputable def c3698M : Machine 4 := unpackMachine4 15893471217
noncomputable def c3698t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00c30ff3003803f20003bc00e0c334f00d00334f030000c03030003c7c032
noncomputable def c3698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c3698t⟩
theorem c3698t_closed : every (GhostNGram.checkLocal c3698M c3698S 2) c3698t.values = true := by
  decide +kernel
noncomputable def c3698 : VerifiedNonhalting4 := ⟨c3698M,
  GhostNGram.check_neverHalts c3698M c3698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3698t_closed)⟩
noncomputable def c3699M : Machine 4 := unpackMachine4 15909471217
noncomputable def c3699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80cdc3370f100c0c3003c7c0d
noncomputable def c3699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fc03ecfc8ff2ffcb03e
noncomputable def c3699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3699tl c3699tr
noncomputable def c3699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3699t⟩
theorem c3699tl_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699tl.values = true := by
  decide +kernel
theorem c3699tr_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699tr.values = true := by
  decide +kernel
theorem c3699t_closed : every (GhostNGram.checkLocal c3699M c3699S 1) c3699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3699tl c3699tr (by decide +kernel) c3699tl_closed c3699tr_closed
noncomputable def c3699 : VerifiedNonhalting4 := ⟨c3699M,
  GhostNGram.check_neverHalts c3699M c3699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3699t_closed)⟩
noncomputable def c3700M : Machine 4 := unpackMachine4 15925471217
noncomputable def c3700tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff340fcd0ff3433cd3c034f0cd3cf3400f10ffc0fff03cfc000303c3c033f003fc00ff1
noncomputable def c3700tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0c3fc33fff3ff80ffe33ffb300330ffbc0fe00ffbc03e00fc80ff2303fbc3fe
noncomputable def c3700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3700tl c3700tr
noncomputable def c3700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3700t⟩
theorem c3700tl_closed : every (GhostNGram.checkLocal c3700M c3700S 2) c3700tl.values = true := by
  decide +kernel
theorem c3700tr_closed : every (GhostNGram.checkLocal c3700M c3700S 2) c3700tr.values = true := by
  decide +kernel
theorem c3700t_closed : every (GhostNGram.checkLocal c3700M c3700S 2) c3700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3700tl c3700tr (by decide +kernel) c3700tl_closed c3700tr_closed
noncomputable def c3700 : VerifiedNonhalting4 := ⟨c3700M,
  GhostNGram.check_neverHalts c3700M c3700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3700t_closed)⟩
noncomputable def c3701M : Machine 4 := unpackMachine4 15957471217
noncomputable def c3701tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xef500003827aaa0dfb785eaafb7ede1000fbf478f4000799191d7aaa0003684077f98c5450000c644a04003efcc8f00000000ca04077fb7e8a800000000600077837e8a80001e632320077800050d
noncomputable def c3701tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7aafedfb0ccef56fd8adf3bd40022a7c0038003797000ec645e5deab837ec333bd5bf6fd5807e7b7e6463bd4006fd580096fcc6460000c894e08ef56fccbb201f80df9919ea38000403
noncomputable def c3701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c3701tl c3701tr
noncomputable def c3701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x7b7e06fdbf6c00db191df99e6300018000), (unpackWindows 4 3 5 0x1de77a80038000), c3701t⟩
theorem c3701tl_closed : every (GhostNGram.checkLocal c3701M c3701S 2) c3701tl.values = true := by
  decide +kernel
theorem c3701tr_closed : every (GhostNGram.checkLocal c3701M c3701S 2) c3701tr.values = true := by
  decide +kernel
theorem c3701t_closed : every (GhostNGram.checkLocal c3701M c3701S 2) c3701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c3701tl c3701tr (by decide +kernel) c3701tl_closed c3701tr_closed
noncomputable def c3701 : VerifiedNonhalting4 := ⟨c3701M,
  GhostNGram.check_neverHalts c3701M c3701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3701t_closed)⟩
noncomputable def c3702M : Machine 4 := unpackMachine4 15989471217
noncomputable def c3702tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c43ff03ffc0f3f0000c0f0f00cfc00ff0
noncomputable def c3702tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff340fcd0ff3433cd03fc4f00d3c334f3cd
noncomputable def c3702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3702tll c3702tlr
noncomputable def c3702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc30ff0cfff300333ffbcffef00ffc3fe00ff8c3fe303f803f203fcbc03ef03f80ffe
noncomputable def c3702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3702tl c3702tr
noncomputable def c3702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3702t⟩
theorem c3702tll_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702tll.values = true := by
  decide +kernel
theorem c3702tlr_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702tlr.values = true := by
  decide +kernel
theorem c3702tl_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3702tll c3702tlr (by decide +kernel) c3702tll_closed c3702tlr_closed
theorem c3702tr_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702tr.values = true := by
  decide +kernel
theorem c3702t_closed : every (GhostNGram.checkLocal c3702M c3702S 2) c3702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3702tl c3702tr (by decide +kernel) c3702tl_closed c3702tr_closed
noncomputable def c3702 : VerifiedNonhalting4 := ⟨c3702M,
  GhostNGram.check_neverHalts c3702M c3702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3702t_closed)⟩
noncomputable def c3703M : Machine 4 := unpackMachine4 16069471217
noncomputable def c3703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333ffff2cfc8ff2c03b0323337ccdc3c4030f0c00f1f0343f2
noncomputable def c3703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3703t⟩
theorem c3703t_closed : every (GhostNGram.checkLocal c3703M c3703S 1) c3703t.values = true := by
  decide +kernel
noncomputable def c3703 : VerifiedNonhalting4 := ⟨c3703M,
  GhostNGram.check_neverHalts c3703M c3703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3703t_closed)⟩
noncomputable def c3704M : Machine 4 := unpackMachine4 16072671217
noncomputable def c3704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f034ccdf3340f1c3c403100c3c30f0c700d
noncomputable def c3704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff338c3330ffff2c03b3f2c3c83f23fc8cce
noncomputable def c3704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3704tl c3704tr
noncomputable def c3704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3704t⟩
theorem c3704tl_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704tl.values = true := by
  decide +kernel
theorem c3704tr_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704tr.values = true := by
  decide +kernel
theorem c3704t_closed : every (GhostNGram.checkLocal c3704M c3704S 1) c3704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3704tl c3704tr (by decide +kernel) c3704tl_closed c3704tr_closed
noncomputable def c3704 : VerifiedNonhalting4 := ⟨c3704M,
  GhostNGram.check_neverHalts c3704M c3704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3704t_closed)⟩
noncomputable def c3705M : Machine 4 := unpackMachine4 16075871217
noncomputable def c3705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3370f100c3c3003c7c0d
noncomputable def c3705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333ffff20fcb3f23fcb00e
noncomputable def c3705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3705tl c3705tr
noncomputable def c3705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3705t⟩
theorem c3705tl_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705tl.values = true := by
  decide +kernel
theorem c3705tr_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705tr.values = true := by
  decide +kernel
theorem c3705t_closed : every (GhostNGram.checkLocal c3705M c3705S 1) c3705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3705tl c3705tr (by decide +kernel) c3705tl_closed c3705tr_closed
noncomputable def c3705 : VerifiedNonhalting4 := ⟨c3705M,
  GhostNGram.check_neverHalts c3705M c3705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3705t_closed)⟩
noncomputable def c3706M : Machine 4 := unpackMachine4 16079071217
noncomputable def c3706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd03c70f100c0c30f0c3c0d
noncomputable def c3706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc03330cccffffc800e0fcb3f23fcb00e
noncomputable def c3706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3706tl c3706tr
noncomputable def c3706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3706t⟩
theorem c3706tl_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706tl.values = true := by
  decide +kernel
theorem c3706tr_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706tr.values = true := by
  decide +kernel
theorem c3706t_closed : every (GhostNGram.checkLocal c3706M c3706S 1) c3706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3706tl c3706tr (by decide +kernel) c3706tl_closed c3706tr_closed
noncomputable def c3706 : VerifiedNonhalting4 := ⟨c3706M,
  GhostNGram.check_neverHalts c3706M c3706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3706t_closed)⟩
noncomputable def c3707M : Machine 4 := unpackMachine4 16088671217
noncomputable def c3707tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc7033130cc7c331cc0c4f031000c0f0300c0c40331
noncomputable def c3707tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc34fcf1ff3c4f00dc03c4f0f13ccc7f331003c7f0f1
noncomputable def c3707tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c3707tlll c3707tllr
noncomputable def c3707tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c340f0dc3c34cf0dccc34f30d30c37c30d0cc37f30d
noncomputable def c3707tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2f00c800f2c03c830cdcfc34ff0dffc3730cd
noncomputable def c3707tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c3707tlrl c3707tlrr
noncomputable def c3707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c3707tll c3707tlr
noncomputable def c3707trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc8fcf2ff3c803f2f33c83cf2033cb0cf2333cb3cf2
noncomputable def c3707trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc333830cecc3380ccec0338c0cef0fc8c00e0033bc0ce
noncomputable def c3707trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c3707trll c3707trlr
noncomputable def c3707trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cf33ce3cf3bf3ce3f33bfccef33383ccecf33833ce
noncomputable def c3707trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cff0c3ff30ff0f3fcf33fcc0fc333fcccfff33f
noncomputable def c3707trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c3707trrl c3707trrr
noncomputable def c3707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c3707trl c3707trr
noncomputable def c3707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c3707tl c3707tr
noncomputable def c3707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3707t⟩
theorem c3707tlll_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707tlll.values = true := by
  decide +kernel
theorem c3707tllr_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707tllr.values = true := by
  decide +kernel
theorem c3707tll_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c3707tlll c3707tllr (by decide +kernel) c3707tlll_closed c3707tllr_closed
theorem c3707tlrl_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707tlrl.values = true := by
  decide +kernel
theorem c3707tlrr_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707tlrr.values = true := by
  decide +kernel
theorem c3707tlr_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c3707tlrl c3707tlrr (by decide +kernel) c3707tlrl_closed c3707tlrr_closed
theorem c3707tl_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c3707tll c3707tlr (by decide +kernel) c3707tll_closed c3707tlr_closed
theorem c3707trll_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707trll.values = true := by
  decide +kernel
theorem c3707trlr_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707trlr.values = true := by
  decide +kernel
theorem c3707trl_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c3707trll c3707trlr (by decide +kernel) c3707trll_closed c3707trlr_closed
theorem c3707trrl_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707trrl.values = true := by
  decide +kernel
theorem c3707trrr_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707trrr.values = true := by
  decide +kernel
theorem c3707trr_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c3707trrl c3707trrr (by decide +kernel) c3707trrl_closed c3707trrr_closed
theorem c3707tr_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c3707trl c3707trr (by decide +kernel) c3707trl_closed c3707trr_closed
theorem c3707t_closed : every (GhostNGram.checkLocal c3707M c3707S 2) c3707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c3707tl c3707tr (by decide +kernel) c3707tl_closed c3707tr_closed
noncomputable def c3707 : VerifiedNonhalting4 := ⟨c3707M,
  GhostNGram.check_neverHalts c3707M c3707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3707t_closed)⟩
noncomputable def c3708M : Machine 4 := unpackMachine4 16091871217
noncomputable def c3708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0cb0f100c3c3003c7c0d
noncomputable def c3708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cfc3333ffff20fcb3f23fcb00e
noncomputable def c3708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3708tl c3708tr
noncomputable def c3708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3708t⟩
theorem c3708tl_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tl.values = true := by
  decide +kernel
theorem c3708tr_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708tr.values = true := by
  decide +kernel
theorem c3708t_closed : every (GhostNGram.checkLocal c3708M c3708S 1) c3708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3708tl c3708tr (by decide +kernel) c3708tl_closed c3708tr_closed
noncomputable def c3708 : VerifiedNonhalting4 := ⟨c3708M,
  GhostNGram.check_neverHalts c3708M c3708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3708t_closed)⟩
noncomputable def c3709M : Machine 4 := unpackMachine4 16095071217
noncomputable def c3709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ccdf3370f100c3c3003c7c0d
noncomputable def c3709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ff00ecfc8ff2ffc8c33
noncomputable def c3709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3709tl c3709tr
noncomputable def c3709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3709t⟩
theorem c3709tl_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709tl.values = true := by
  decide +kernel
theorem c3709tr_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709tr.values = true := by
  decide +kernel
theorem c3709t_closed : every (GhostNGram.checkLocal c3709M c3709S 1) c3709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3709tl c3709tr (by decide +kernel) c3709tl_closed c3709tr_closed
noncomputable def c3709 : VerifiedNonhalting4 := ⟨c3709M,
  GhostNGram.check_neverHalts c3709M c3709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3709t_closed)⟩
noncomputable def c3710M : Machine 4 := unpackMachine4 16101471217
noncomputable def c3710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd03c70f100c0c30f0c3c0d
noncomputable def c3710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0f8c3333ffff20fcb3f23fc803e
noncomputable def c3710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3710tl c3710tr
noncomputable def c3710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3710t⟩
theorem c3710tl_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710tl.values = true := by
  decide +kernel
theorem c3710tr_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710tr.values = true := by
  decide +kernel
theorem c3710t_closed : every (GhostNGram.checkLocal c3710M c3710S 1) c3710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3710tl c3710tr (by decide +kernel) c3710tl_closed c3710tr_closed
noncomputable def c3710 : VerifiedNonhalting4 := ⟨c3710M,
  GhostNGram.check_neverHalts c3710M c3710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3710t_closed)⟩
noncomputable def c3711M : Machine 4 := unpackMachine4 16104671217
noncomputable def c3711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc0d3337ccd03c70f100c3c3030c4c0d
noncomputable def c3711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc3f8c3333ff03ecfc8ff2ffc80fe
noncomputable def c3711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3711tl c3711tr
noncomputable def c3711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3711t⟩
theorem c3711tl_closed : every (GhostNGram.checkLocal c3711M c3711S 1) c3711tl.values = true := by
  decide +kernel
theorem c3711tr_closed : every (GhostNGram.checkLocal c3711M c3711S 1) c3711tr.values = true := by
  decide +kernel
theorem c3711t_closed : every (GhostNGram.checkLocal c3711M c3711S 1) c3711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3711tl c3711tr (by decide +kernel) c3711tl_closed c3711tr_closed
noncomputable def c3711 : VerifiedNonhalting4 := ⟨c3711M,
  GhostNGram.check_neverHalts c3711M c3711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3711t_closed)⟩
noncomputable def c3712M : Machine 4 := unpackMachine4 16107871217
noncomputable def c3712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0cb0f100c3c3003c7c0d
noncomputable def c3712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ff03ecfc8ff2ffc8c33
noncomputable def c3712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3712tl c3712tr
noncomputable def c3712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3712t⟩
theorem c3712tl_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712tl.values = true := by
  decide +kernel
theorem c3712tr_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712tr.values = true := by
  decide +kernel
theorem c3712t_closed : every (GhostNGram.checkLocal c3712M c3712S 1) c3712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3712tl c3712tr (by decide +kernel) c3712tl_closed c3712tr_closed
noncomputable def c3712 : VerifiedNonhalting4 := ⟨c3712M,
  GhostNGram.check_neverHalts c3712M c3712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3712t_closed)⟩
noncomputable def c3713M : Machine 4 := unpackMachine4 16111071217
noncomputable def c3713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333ffff2cfc8ff2c0fb0323337ccdc3c4030f0c00f1f0343f2
noncomputable def c3713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3713t⟩
theorem c3713t_closed : every (GhostNGram.checkLocal c3713M c3713S 1) c3713t.values = true := by
  decide +kernel
noncomputable def c3713 : VerifiedNonhalting4 := ⟨c3713M,
  GhostNGram.check_neverHalts c3713M c3713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3713t_closed)⟩
noncomputable def c3714M : Machine 4 := unpackMachine4 16120671217
noncomputable def c3714tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f100c3c3003c4cf1
noncomputable def c3714tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f37ccdffc7c0d33343cd
noncomputable def c3714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3714tll c3714tlr
noncomputable def c3714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffcc333ffbffe33fc3fe03fb0feffc83f2cfc8ff2c0fb3fe
noncomputable def c3714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3714tl c3714tr
noncomputable def c3714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3714t⟩
theorem c3714tll_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tll.values = true := by
  decide +kernel
theorem c3714tlr_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tlr.values = true := by
  decide +kernel
theorem c3714tl_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3714tll c3714tlr (by decide +kernel) c3714tll_closed c3714tlr_closed
theorem c3714tr_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tr.values = true := by
  decide +kernel
theorem c3714t_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3714tl c3714tr (by decide +kernel) c3714tl_closed c3714tr_closed
noncomputable def c3714 : VerifiedNonhalting4 := ⟨c3714M,
  GhostNGram.check_neverHalts c3714M c3714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3714t_closed)⟩
noncomputable def c3715M : Machine 4 := unpackMachine4 16123871217
noncomputable def c3715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233cbfcdc0cbcf233370f1f037c3100c3c3003c7ccd
noncomputable def c3715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc33f0ffcff3ff83fecff8cfec0fb0fef3fbffe
noncomputable def c3715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3715tl c3715tr
noncomputable def c3715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3715t⟩
theorem c3715tl_closed : every (GhostNGram.checkLocal c3715M c3715S 1) c3715tl.values = true := by
  decide +kernel
theorem c3715tr_closed : every (GhostNGram.checkLocal c3715M c3715S 1) c3715tr.values = true := by
  decide +kernel
theorem c3715t_closed : every (GhostNGram.checkLocal c3715M c3715S 1) c3715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3715tl c3715tr (by decide +kernel) c3715tl_closed c3715tr_closed
noncomputable def c3715 : VerifiedNonhalting4 := ⟨c3715M,
  GhostNGram.check_neverHalts c3715M c3715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3715t_closed)⟩
noncomputable def c3716M : Machine 4 := unpackMachine4 16194271217
noncomputable def c3716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ccff2ffcbc330fcb032f0cb0f100c00f1f0373f2
noncomputable def c3716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3716t⟩
theorem c3716t_closed : every (GhostNGram.checkLocal c3716M c3716S 1) c3716t.values = true := by
  decide +kernel
noncomputable def c3716 : VerifiedNonhalting4 := ⟨c3716M,
  GhostNGram.check_neverHalts c3716M c3716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3716t_closed)⟩
noncomputable def c3717M : Machine 4 := unpackMachine4 16258271217
noncomputable def c3717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc333fcbff2f0cf0320fcb0f100c00f1f0373f2
noncomputable def c3717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3717t⟩
theorem c3717t_closed : every (GhostNGram.checkLocal c3717M c3717S 1) c3717t.values = true := by
  decide +kernel
noncomputable def c3717 : VerifiedNonhalting4 := ⟨c3717M,
  GhostNGram.check_neverHalts c3717M c3717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3717t_closed)⟩
noncomputable def c3718M : Machine 4 := unpackMachine4 16386271237
noncomputable def c3718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff3fc83f2cfcbff2f0340f1c3c40cc00c000cc333032
noncomputable def c3718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3718t⟩
theorem c3718t_closed : every (GhostNGram.checkLocal c3718M c3718S 1) c3718t.values = true := by
  decide +kernel
noncomputable def c3718 : VerifiedNonhalting4 := ⟨c3718M,
  GhostNGram.check_neverHalts c3718M c3718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3718t_closed)⟩
noncomputable def c3719M : Machine 4 := unpackMachine4 16386271257
noncomputable def c3719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fcff20fcb3f2ffc80320037c0d03c403003330ccc3c7032
noncomputable def c3719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3719t⟩
theorem c3719t_closed : every (GhostNGram.checkLocal c3719M c3719S 1) c3719t.values = true := by
  decide +kernel
noncomputable def c3719 : VerifiedNonhalting4 := ⟨c3719M,
  GhostNGram.check_neverHalts c3719M c3719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3719t_closed)⟩
noncomputable def c3720M : Machine 4 := unpackMachine4 16386271457
noncomputable def c3720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff3fc83f2cfcbff2f0370f130370fc00c00fc03c7032
noncomputable def c3720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3720t⟩
theorem c3720t_closed : every (GhostNGram.checkLocal c3720M c3720S 1) c3720t.values = true := by
  decide +kernel
noncomputable def c3720 : VerifiedNonhalting4 := ⟨c3720M,
  GhostNGram.check_neverHalts c3720M c3720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3720t_closed)⟩
noncomputable def c3721M : Machine 4 := unpackMachine4 16386271577
noncomputable def c3721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fc8c33c0cb0f1f0370fc00c00fc03c43f2
noncomputable def c3721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3721t⟩
theorem c3721t_closed : every (GhostNGram.checkLocal c3721M c3721S 1) c3721t.values = true := by
  decide +kernel
noncomputable def c3721 : VerifiedNonhalting4 := ⟨c3721M,
  GhostNGram.check_neverHalts c3721M c3721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3721t_closed)⟩
noncomputable def c3722M : Machine 4 := unpackMachine4 16453471217
noncomputable def c3722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccffffcb3f23fc800ec0c80cdc3370f100c00f1f0343f2
noncomputable def c3722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3722t⟩
theorem c3722t_closed : every (GhostNGram.checkLocal c3722M c3722S 1) c3722t.values = true := by
  decide +kernel
noncomputable def c3722 : VerifiedNonhalting4 := ⟨c3722M,
  GhostNGram.check_neverHalts c3722M c3722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3722t_closed)⟩
noncomputable def c3723M : Machine 4 := unpackMachine4 16485471217
noncomputable def c3723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333ffff2cfc8ff200fb03203370cdc3c403030c00f1f0343f2
noncomputable def c3723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3723t⟩
theorem c3723t_closed : every (GhostNGram.checkLocal c3723M c3723S 1) c3723t.values = true := by
  decide +kernel
noncomputable def c3723 : VerifiedNonhalting4 := ⟨c3723M,
  GhostNGram.check_neverHalts c3723M c3723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3723t_closed)⟩
noncomputable def c3724M : Machine 4 := unpackMachine4 16533471217
noncomputable def c3724tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6538201df4631514ef50000382000e9a474f4077800050d00014646474003e691d3d0000000ca04003a68c8e8000f9a323a0077d3348a80000000060007781348a8000146323200003191281
noncomputable def c3724tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7aae04d32cdeabd334cb3000e000de5cef56699a5e7a8e000120c003b19179701f54cd1918009668c64601f404d1918ef5668cbb23bd40026878ef5268cbb200249a31918ef52699a5e
noncomputable def c3724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52581250) c3724tl c3724tr
noncomputable def c3724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19a6534cd3340268c647346268ca31800240018000), (unpackWindows 4 3 5 0x1de77a80038000), c3724t⟩
theorem c3724tl_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724tl.values = true := by
  decide +kernel
theorem c3724tr_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724tr.values = true := by
  decide +kernel
theorem c3724t_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52581250) c3724tl c3724tr (by decide +kernel) c3724tl_closed c3724tr_closed
noncomputable def c3724 : VerifiedNonhalting4 := ⟨c3724M,
  GhostNGram.check_neverHalts c3724M c3724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3724t_closed)⟩
noncomputable def c3725M : Machine 4 := unpackMachine4 16565471217
noncomputable def c3725tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff340fcd0ff3433cd3c034f0cd3cf3400f10ffc0fff03cfc000303c3c033f003fc00ff1
noncomputable def c3725tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0c3fc33fff3ff80ffe33ffb303330ffbc0fe00ffbc03e00fc80ff2303fbc3fe
noncomputable def c3725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3725tl c3725tr
noncomputable def c3725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3725t⟩
theorem c3725tl_closed : every (GhostNGram.checkLocal c3725M c3725S 2) c3725tl.values = true := by
  decide +kernel
theorem c3725tr_closed : every (GhostNGram.checkLocal c3725M c3725S 2) c3725tr.values = true := by
  decide +kernel
theorem c3725t_closed : every (GhostNGram.checkLocal c3725M c3725S 2) c3725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3725tl c3725tr (by decide +kernel) c3725tl_closed c3725tr_closed
noncomputable def c3725 : VerifiedNonhalting4 := ⟨c3725M,
  GhostNGram.check_neverHalts c3725M c3725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3725t_closed)⟩
noncomputable def c3726M : Machine 4 := unpackMachine4 16578271217
noncomputable def c3726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3fccff30ccff2ffc80ff0fcbc0dc0cb0f100c00f130373f2
noncomputable def c3726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3726t⟩
theorem c3726t_closed : every (GhostNGram.checkLocal c3726M c3726S 1) c3726t.values = true := by
  decide +kernel
noncomputable def c3726 : VerifiedNonhalting4 := ⟨c3726M,
  GhostNGram.check_neverHalts c3726M c3726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3726t_closed)⟩
noncomputable def c3727M : Machine 4 := unpackMachine4 15426279217
noncomputable def c3727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcff2ffcb003f0343f200c00f1c3c73f2
noncomputable def c3727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3727t⟩
theorem c3727t_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727t.values = true := by
  decide +kernel
noncomputable def c3727 : VerifiedNonhalting4 := ⟨c3727M,
  GhostNGram.check_neverHalts c3727M c3727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3727t_closed)⟩
noncomputable def c3728M : Machine 4 := unpackMachine4 15554279217
noncomputable def c3728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc00cff2ffc8c030fc8032c0cb0f100c00f1f0373f2
noncomputable def c3728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3728t⟩
theorem c3728t_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728t.values = true := by
  decide +kernel
noncomputable def c3728 : VerifiedNonhalting4 := ⟨c3728M,
  GhostNGram.check_neverHalts c3728M c3728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3728t_closed)⟩
noncomputable def c3729M : Machine 4 := unpackMachine4 15618279217
noncomputable def c3729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffffc8003c00c3f2cfcb0f100c00f1f034ff2
noncomputable def c3729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3729t⟩
theorem c3729t_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729t.values = true := by
  decide +kernel
noncomputable def c3729 : VerifiedNonhalting4 := ⟨c3729M,
  GhostNGram.check_neverHalts c3729M c3729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3729t_closed)⟩
noncomputable def c3730M : Machine 4 := unpackMachine4 15765479217
noncomputable def c3730tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c4ff30cc0c400f13ccc00f30000c0f0300ccc03f30
noncomputable def c3730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc373ff13c034f30d0cfc733f1033c43cf1cf3c43ff1
noncomputable def c3730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c3730tll c3730tlr
noncomputable def c3730trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf030c0fce33f3bc0033033803ce033343ccd00fc8c3ce
noncomputable def c3730trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff03cfccf3f0c3fc033ff0f0fcfc3300fcc33f
noncomputable def c3730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c3730trl c3730trr
noncomputable def c3730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c3730tl c3730tr
noncomputable def c3730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3300), c3730t⟩
theorem c3730tll_closed : every (GhostNGram.checkLocal c3730M c3730S 2) c3730tll.values = true := by
  decide +kernel
theorem c3730tlr_closed : every (GhostNGram.checkLocal c3730M c3730S 2) c3730tlr.values = true := by
  decide +kernel
theorem c3730tl_closed : every (GhostNGram.checkLocal c3730M c3730S 2) c3730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c3730tll c3730tlr (by decide +kernel) c3730tll_closed c3730tlr_closed
theorem c3730trl_closed : every (GhostNGram.checkLocal c3730M c3730S 2) c3730trl.values = true := by
  decide +kernel
theorem c3730trr_closed : every (GhostNGram.checkLocal c3730M c3730S 2) c3730trr.values = true := by
  decide +kernel
theorem c3730tr_closed : every (GhostNGram.checkLocal c3730M c3730S 2) c3730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c3730trl c3730trr (by decide +kernel) c3730trl_closed c3730trr_closed
theorem c3730t_closed : every (GhostNGram.checkLocal c3730M c3730S 2) c3730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c3730tl c3730tr (by decide +kernel) c3730tl_closed c3730tr_closed
noncomputable def c3730 : VerifiedNonhalting4 := ⟨c3730M,
  GhostNGram.check_neverHalts c3730M c3730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3730t_closed)⟩
noncomputable def c3731M : Machine 4 := unpackMachine4 15797479217
noncomputable def c3731t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc03fff000c03f2303f8c03f0c33400f13c03433f0000c0f030cc0c40fcd
noncomputable def c3731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c3731t⟩
theorem c3731t_closed : every (GhostNGram.checkLocal c3731M c3731S 2) c3731t.values = true := by
  decide +kernel
noncomputable def c3731 : VerifiedNonhalting4 := ⟨c3731M,
  GhostNGram.check_neverHalts c3731M c3731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3731t_closed)⟩
noncomputable def c3732M : Machine 4 := unpackMachine4 16072679217
noncomputable def c3732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc0d03370cd03c70f100c0c3030c400d
noncomputable def c3732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0cc03f33ff0ce3fcbff20338033
noncomputable def c3732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3732tl c3732tr
noncomputable def c3732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3732t⟩
theorem c3732tl_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732tl.values = true := by
  decide +kernel
theorem c3732tr_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732tr.values = true := by
  decide +kernel
theorem c3732t_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3732tl c3732tr (by decide +kernel) c3732tl_closed c3732tr_closed
noncomputable def c3732 : VerifiedNonhalting4 := ⟨c3732M,
  GhostNGram.check_neverHalts c3732M c3732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3732t_closed)⟩
noncomputable def c3733M : Machine 4 := unpackMachine4 16075879217
noncomputable def c3733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403203370cd33340f1c3c7c3000c0c3030c7c0d
noncomputable def c3733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cc03fc0fc0cec33bff2cfc8ff2003b033
noncomputable def c3733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3733tl c3733tr
noncomputable def c3733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3733t⟩
theorem c3733tl_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tl.values = true := by
  decide +kernel
theorem c3733tr_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tr.values = true := by
  decide +kernel
theorem c3733t_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3733tl c3733tr (by decide +kernel) c3733tl_closed c3733tr_closed
noncomputable def c3733 : VerifiedNonhalting4 := ⟨c3733M,
  GhostNGram.check_neverHalts c3733M c3733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3733t_closed)⟩
noncomputable def c3734M : Machine 4 := unpackMachine4 16079079217
noncomputable def c3734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0340cdc3340f100c0c3030c70f1
noncomputable def c3734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc03f33ff0ce3fcbff2033b033
noncomputable def c3734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3734tl c3734tr
noncomputable def c3734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3734t⟩
theorem c3734tl_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734tl.values = true := by
  decide +kernel
theorem c3734tr_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734tr.values = true := by
  decide +kernel
theorem c3734t_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3734tl c3734tr (by decide +kernel) c3734tl_closed c3734tr_closed
noncomputable def c3734 : VerifiedNonhalting4 := ⟨c3734M,
  GhostNGram.check_neverHalts c3734M c3734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3734t_closed)⟩
noncomputable def c3735M : Machine 4 := unpackMachine4 16095079217
noncomputable def c3735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdcf34fcdc337c0d03343cdc3c4c3103c4cf000c0c30f3c0c0d
noncomputable def c3735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3fccff00fcf33fccc0ff0ccf0cec0cfff2cfc8ff2033b333
noncomputable def c3735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3735tl c3735tr
noncomputable def c3735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3735t⟩
theorem c3735tl_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735tl.values = true := by
  decide +kernel
theorem c3735tr_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735tr.values = true := by
  decide +kernel
theorem c3735t_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3735tl c3735tr (by decide +kernel) c3735tl_closed c3735tr_closed
noncomputable def c3735 : VerifiedNonhalting4 := ⟨c3735M,
  GhostNGram.check_neverHalts c3735M c3735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3735t_closed)⟩
noncomputable def c3736M : Machine 4 := unpackMachine4 16104679217
noncomputable def c3736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3037c0d03340f100c0c3030c70f1
noncomputable def c3736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0cc03f33fc0fecfc8ff2ffcb0fe
noncomputable def c3736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3736tl c3736tr
noncomputable def c3736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3736t⟩
theorem c3736tl_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736tl.values = true := by
  decide +kernel
theorem c3736tr_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736tr.values = true := by
  decide +kernel
theorem c3736t_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3736tl c3736tr (by decide +kernel) c3736tl_closed c3736tr_closed
noncomputable def c3736 : VerifiedNonhalting4 := ⟨c3736M,
  GhostNGram.check_neverHalts c3736M c3736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3736t_closed)⟩
noncomputable def c3737M : Machine 4 := unpackMachine4 16107879217
noncomputable def c3737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337c3203370cd33340f1c3c7c3000c0c3030c7c0d
noncomputable def c3737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0cc03fc0fc0fec3fbff2cfc8ff230fb033
noncomputable def c3737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3737tl c3737tr
noncomputable def c3737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3737t⟩
theorem c3737tl_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737tl.values = true := by
  decide +kernel
theorem c3737tr_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737tr.values = true := by
  decide +kernel
theorem c3737t_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3737tl c3737tr (by decide +kernel) c3737tl_closed c3737tr_closed
noncomputable def c3737 : VerifiedNonhalting4 := ⟨c3737M,
  GhostNGram.check_neverHalts c3737M c3737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3737t_closed)⟩
noncomputable def c3738M : Machine 4 := unpackMachine4 16111079217
noncomputable def c3738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbc0d03370cdf0c40f100c0c3030c70f1
noncomputable def c3738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc03f30ffc3f33fbcfeffc80fec3fb033
noncomputable def c3738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3738tl c3738tr
noncomputable def c3738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3738t⟩
theorem c3738tl_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738tl.values = true := by
  decide +kernel
theorem c3738tr_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738tr.values = true := by
  decide +kernel
theorem c3738t_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3738tl c3738tr (by decide +kernel) c3738tl_closed c3738tr_closed
noncomputable def c3738 : VerifiedNonhalting4 := ⟨c3738M,
  GhostNGram.check_neverHalts c3738M c3738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3738t_closed)⟩
noncomputable def c3739M : Machine 4 := unpackMachine4 16120679217
noncomputable def c3739tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30373f13fc7ff103c70f100c0c3030c43f1
noncomputable def c3739tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2cf34fcdff37ccd03370cd33343cd
noncomputable def c3739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3739tll c3739tlr
noncomputable def c3739trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffb0fe3fcbff203f83fe
noncomputable def c3739trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0fc0ffc3ffcff
noncomputable def c3739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c3739trl c3739trr
noncomputable def c3739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3739tl c3739tr
noncomputable def c3739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3739t⟩
theorem c3739tll_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739tll.values = true := by
  decide +kernel
theorem c3739tlr_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739tlr.values = true := by
  decide +kernel
theorem c3739tl_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3739tll c3739tlr (by decide +kernel) c3739tll_closed c3739tlr_closed
theorem c3739trl_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739trl.values = true := by
  decide +kernel
theorem c3739trr_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739trr.values = true := by
  decide +kernel
theorem c3739tr_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c3739trl c3739trr (by decide +kernel) c3739trl_closed c3739trr_closed
theorem c3739t_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3739tl c3739tr (by decide +kernel) c3739tl_closed c3739tr_closed
noncomputable def c3739 : VerifiedNonhalting4 := ⟨c3739M,
  GhostNGram.check_neverHalts c3739M c3739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3739t_closed)⟩
noncomputable def c3740M : Machine 4 := unpackMachine4 16123879217
noncomputable def c3740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0340cdc3340f100c0c3030c70f1
noncomputable def c3740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc03f33ff0fe3fcbff203fb033
noncomputable def c3740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3740tl c3740tr
noncomputable def c3740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3740t⟩
theorem c3740tl_closed : every (GhostNGram.checkLocal c3740M c3740S 1) c3740tl.values = true := by
  decide +kernel
theorem c3740tr_closed : every (GhostNGram.checkLocal c3740M c3740S 1) c3740tr.values = true := by
  decide +kernel
theorem c3740t_closed : every (GhostNGram.checkLocal c3740M c3740S 1) c3740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3740tl c3740tr (by decide +kernel) c3740tl_closed c3740tr_closed
noncomputable def c3740 : VerifiedNonhalting4 := ⟨c3740M,
  GhostNGram.check_neverHalts c3740M c3740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3740t_closed)⟩
noncomputable def c3741M : Machine 4 := unpackMachine4 16149479217
noncomputable def c3741tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x12538014eaa9ec000003853aa119800000ed5bbe4660001c7cf6b097a4000000759bc36400000000000018000071e002922a28a7013800a48b8c000000dd9bc3640
noncomputable def c3741tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x75423201d0000033786c28040071e00000140da7013800000605538c12000000a01a702b9d72f24d429c0af45cbc93501e284800000280400000000030a01
noncomputable def c3741tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 82533802714636080) c3741tlll c3741tllr
noncomputable def c3741tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x2bd4960029d72a9001c7b766f121b52538014917609d00416800a759a8603042000053a4900003852454c0f40000ed612f303d0e60f800014e9240071e759bc486d
noncomputable def c3741tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x1e929d1893dac040105b3dab766f91e9299d553dac0604c7614eb9a2f11e929cf6ade03369c0ae7554fa8d5a702bd1893ea35604c76e68b9a2f1
noncomputable def c3741tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 34421723379892429) c3741tlrl c3741tlrr
noncomputable def c3741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 59578195997) c3741tll c3741tlr
noncomputable def c3741trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x7300029d507e000003c3614380838f14000052426809c6000014909925380e5e49995d0e623c49ed5bc26bd49675cd17311af525d17345cc4400000001850e02
noncomputable def c3741trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0xe3d22a9ed6153a057a814eb9792e815ea39a2e5e4ba9c09945cd188ee00008053acde2d800020d5bb378b6a70261d734623b8007313dab77d1e
noncomputable def c3741trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 188031881556350086) c3741trll c3741trlr
noncomputable def c3741trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x20d5bbe5a8fa7018000a49097d25380000054e7700008053aa16a3c0000ecde1b1e170e3c5000000480e027180000012030000380000c785c00730002923e57
noncomputable def c3741trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x815ea39a3125cfe9c09945cbc7727815ea053aaa5cfc38f48d5bb3a6f3494e02a9ed6bb7d25381127b5aedf0e3d2053ace9bce9c09875cbc7727
noncomputable def c3741trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 126529111756479) c3741trrl c3741trrr
noncomputable def c3741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16031502969439566) c3741trl c3741trr
noncomputable def c3741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16194615089917705) c3741tl c3741tr
noncomputable def c3741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 26 3 7 0x28b9a275cd1a31279d553dcd1893dac26addf5172f0eb978dd9bc3acde39a2e429d733dab7893daaa9ed5ab76614eb30a755053aa00053acde1b001490000140000600000), (unpackWindows 15 3 7 0x53815e057a83d253a702624a7029c0614e0270e3d2000e60000200038f809c6071e280000e00000), c3741t⟩
theorem c3741tlll_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tlll.values = true := by
  decide +kernel
theorem c3741tllr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tllr.values = true := by
  decide +kernel
theorem c3741tll_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 82533802714636080) c3741tlll c3741tllr (by decide +kernel) c3741tlll_closed c3741tllr_closed
theorem c3741tlrl_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tlrl.values = true := by
  decide +kernel
theorem c3741tlrr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tlrr.values = true := by
  decide +kernel
theorem c3741tlr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 34421723379892429) c3741tlrl c3741tlrr (by decide +kernel) c3741tlrl_closed c3741tlrr_closed
theorem c3741tl_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 59578195997) c3741tll c3741tlr (by decide +kernel) c3741tll_closed c3741tlr_closed
theorem c3741trll_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741trll.values = true := by
  decide +kernel
theorem c3741trlr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741trlr.values = true := by
  decide +kernel
theorem c3741trl_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 188031881556350086) c3741trll c3741trlr (by decide +kernel) c3741trll_closed c3741trlr_closed
theorem c3741trrl_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741trrl.values = true := by
  decide +kernel
theorem c3741trrr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741trrr.values = true := by
  decide +kernel
theorem c3741trr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 126529111756479) c3741trrl c3741trrr (by decide +kernel) c3741trrl_closed c3741trrr_closed
theorem c3741tr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16031502969439566) c3741trl c3741trr (by decide +kernel) c3741trl_closed c3741trr_closed
theorem c3741t_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16194615089917705) c3741tl c3741tr (by decide +kernel) c3741tl_closed c3741tr_closed
noncomputable def c3741 : VerifiedNonhalting4 := ⟨c3741M,
  GhostNGram.check_neverHalts c3741M c3741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3741t_closed)⟩
noncomputable def c3742M : Machine 4 := unpackMachine4 16181479217
noncomputable def c3742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f37cfcd03f3430cdcc3370fcdc03c73031003c733f0000c033f03cfc0f00d
noncomputable def c3742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ffcc3ffcc3fcc03f0c3fc03fff03fbc3f2303fb03f2cff3403f230fcbc033
noncomputable def c3742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c3742tl c3742tr
noncomputable def c3742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c3742t⟩
theorem c3742tl_closed : every (GhostNGram.checkLocal c3742M c3742S 2) c3742tl.values = true := by
  decide +kernel
theorem c3742tr_closed : every (GhostNGram.checkLocal c3742M c3742S 2) c3742tr.values = true := by
  decide +kernel
theorem c3742t_closed : every (GhostNGram.checkLocal c3742M c3742S 2) c3742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c3742tl c3742tr (by decide +kernel) c3742tl_closed c3742tr_closed
noncomputable def c3742 : VerifiedNonhalting4 := ⟨c3742M,
  GhostNGram.check_neverHalts c3742M c3742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3742t_closed)⟩
noncomputable def c3743M : Machine 4 := unpackMachine4 16194279217
noncomputable def c3743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0ccff2ffcbc330fc8c32f0cb0f100c00f1f0373f2
noncomputable def c3743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3743t⟩
theorem c3743t_closed : every (GhostNGram.checkLocal c3743M c3743S 1) c3743t.values = true := by
  decide +kernel
noncomputable def c3743 : VerifiedNonhalting4 := ⟨c3743M,
  GhostNGram.check_neverHalts c3743M c3743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3743t_closed)⟩
noncomputable def c3744M : Machine 4 := unpackMachine4 16258279217
noncomputable def c3744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc33ffcb033f0cc3f2cfcb0f100c00f1f034ff2
noncomputable def c3744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3744t⟩
theorem c3744t_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744t.values = true := by
  decide +kernel
noncomputable def c3744 : VerifiedNonhalting4 := ⟨c3744M,
  GhostNGram.check_neverHalts c3744M c3744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3744t_closed)⟩
noncomputable def c3745M : Machine 4 := unpackMachine4 16386279217
noncomputable def c3745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37c0d0f373cd03c70f100c0cf0f3c0c0d
noncomputable def c3745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33ffff20fcb3f23fcb033
noncomputable def c3745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3745tl c3745tr
noncomputable def c3745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3745t⟩
theorem c3745tl_closed : every (GhostNGram.checkLocal c3745M c3745S 1) c3745tl.values = true := by
  decide +kernel
theorem c3745tr_closed : every (GhostNGram.checkLocal c3745M c3745S 1) c3745tr.values = true := by
  decide +kernel
theorem c3745t_closed : every (GhostNGram.checkLocal c3745M c3745S 1) c3745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3745tl c3745tr (by decide +kernel) c3745tl_closed c3745tr_closed
noncomputable def c3745 : VerifiedNonhalting4 := ⟨c3745M,
  GhostNGram.check_neverHalts c3745M c3745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3745t_closed)⟩
noncomputable def c3746M : Machine 4 := unpackMachine4 16597479217
noncomputable def c3746tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8956be89f808f113caa7900e65ab687308f12ec8c7608955cbe9f80896c29c5680001d3ca5a88000000006000002be836400e6429c5278001f3ca5a88
noncomputable def c3746tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1db4344650e640093c55896c009405d001ce2944650e3c000140d88c40001815404c0000a0100000030a01000341b0a01000252d201d
noncomputable def c3746tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4143569701377) c3746tlll c3746tllr
noncomputable def c3746tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x991e4636b11c145cdd732144cf1b5ced9b0eeeb9baf9991e5536b118956553c0d58956463c0d544cc0054e71c8f40054e710e66bdf98bd44ce9b5ced9
noncomputable def c3746tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xb0ed3d7bba1991c2a7895d991dae7895d8f10e2bc96dc105ae7af298f11f4fb15521042a7af29c1042a7af292105ae7af298f1344fb155
noncomputable def c3746tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13281848554273) c3746tlrl c3746tlrr
noncomputable def c3746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 978915444845) c3746tll c3746tlr
noncomputable def c3746trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x413d7d106ab813d7d1068961cdd90ee8962bdd90ee89902a794f6b680005384e0e882a794ce00001850e020000d850e023278005384e0e89ae794ce
noncomputable def c3746trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xb6800002627001c0031e17001f41b1e1732780002627ab82eb97d461e280001203ab833d7d10633329b56d1e33331b56d1e62300001203
noncomputable def c3746trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 18049650950) c3746trll c3746trlr
noncomputable def c3746trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8f10497b6c70e89ab6670f899029c7aaf00413ca82b700433ca82b70e3ebdf5e938f10005629f88c40092e33001c495323f001efaf323f0e8829c66a7
noncomputable def c3746trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1e933d7bfa38f129b5ab9f8f131b5ab9f1e913d7bfa333313d78f7f33333d78f7f8962be8773fab813ca834fab833ca834fab82ec8a38f
noncomputable def c3746trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9440820361023) c3746trrl c3746trrr
noncomputable def c3746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 978179402283) c3746trl c3746trr
noncomputable def c3746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 12158848449441) c3746tl c3746tr
noncomputable def c3746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 2 7 0xafa1ae7918ebdfaf75cddcf5d3d7954f3ca4f2aec872faeb96adb1b5a6d42a70a7341b0024005000c000), (unpackWindows 17 2 7 0x2264ab8225b896225533326478f122310e8ada03278399004038f001c000), c3746t⟩
theorem c3746tlll_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746tlll.values = true := by
  decide +kernel
theorem c3746tllr_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746tllr.values = true := by
  decide +kernel
theorem c3746tll_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4143569701377) c3746tlll c3746tllr (by decide +kernel) c3746tlll_closed c3746tllr_closed
theorem c3746tlrl_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746tlrl.values = true := by
  decide +kernel
theorem c3746tlrr_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746tlrr.values = true := by
  decide +kernel
theorem c3746tlr_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13281848554273) c3746tlrl c3746tlrr (by decide +kernel) c3746tlrl_closed c3746tlrr_closed
theorem c3746tl_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 978915444845) c3746tll c3746tlr (by decide +kernel) c3746tll_closed c3746tlr_closed
theorem c3746trll_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746trll.values = true := by
  decide +kernel
theorem c3746trlr_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746trlr.values = true := by
  decide +kernel
theorem c3746trl_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 18049650950) c3746trll c3746trlr (by decide +kernel) c3746trll_closed c3746trlr_closed
theorem c3746trrl_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746trrl.values = true := by
  decide +kernel
theorem c3746trrr_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746trrr.values = true := by
  decide +kernel
theorem c3746trr_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9440820361023) c3746trrl c3746trrr (by decide +kernel) c3746trrl_closed c3746trrr_closed
theorem c3746tr_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 978179402283) c3746trl c3746trr (by decide +kernel) c3746trl_closed c3746trr_closed
theorem c3746t_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 12158848449441) c3746tl c3746tr (by decide +kernel) c3746tl_closed c3746tr_closed
noncomputable def c3746 : VerifiedNonhalting4 := ⟨c3746M,
  GhostNGram.check_neverHalts c3746M c3746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3746t_closed)⟩
noncomputable def c3747M : Machine 4 := unpackMachine4 16629479217
noncomputable def c3747tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03400f1c03c4f3f0000c033f0ccfc33031
noncomputable def c3747tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff37cfcd0ff370fcdcc334f0cd03f34cfcd
noncomputable def c3747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c3747tll c3747tlr
noncomputable def c3747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccffcc3ff0cffc03ff0c3ff30ffc0ffcc03ff00ccf0f3303fb03f230fcbc3f2f03fbc03f
noncomputable def c3747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3747tl c3747tr
noncomputable def c3747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c3747t⟩
theorem c3747tll_closed : every (GhostNGram.checkLocal c3747M c3747S 2) c3747tll.values = true := by
  decide +kernel
theorem c3747tlr_closed : every (GhostNGram.checkLocal c3747M c3747S 2) c3747tlr.values = true := by
  decide +kernel
theorem c3747tl_closed : every (GhostNGram.checkLocal c3747M c3747S 2) c3747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c3747tll c3747tlr (by decide +kernel) c3747tll_closed c3747tlr_closed
theorem c3747tr_closed : every (GhostNGram.checkLocal c3747M c3747S 2) c3747tr.values = true := by
  decide +kernel
theorem c3747t_closed : every (GhostNGram.checkLocal c3747M c3747S 2) c3747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3747tl c3747tr (by decide +kernel) c3747tl_closed c3747tr_closed
noncomputable def c3747 : VerifiedNonhalting4 := ⟨c3747M,
  GhostNGram.check_neverHalts c3747M c3747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3747t_closed)⟩
noncomputable def c3748M : Machine 4 := unpackMachine4 15423095257
noncomputable def c3748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3370f1f0c40f1f034f0cfc33c0c00c0c0c0c33031
noncomputable def c3748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffccfef3f8ff2f3c83f2ffcbc3f
noncomputable def c3748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3748tl c3748tr
noncomputable def c3748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3748t⟩
theorem c3748tl_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748tl.values = true := by
  decide +kernel
theorem c3748tr_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748tr.values = true := by
  decide +kernel
theorem c3748t_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3748tl c3748tr (by decide +kernel) c3748tl_closed c3748tr_closed
noncomputable def c3748 : VerifiedNonhalting4 := ⟨c3748M,
  GhostNGram.check_neverHalts c3748M c3748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3748t_closed)⟩
noncomputable def c3749M : Machine 4 := unpackMachine4 15554295277
noncomputable def c3749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fc8c03c0cb0f1f037c0c00c0c0c03c43f2
noncomputable def c3749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3749t⟩
theorem c3749t_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749t.values = true := by
  decide +kernel
noncomputable def c3749 : VerifiedNonhalting4 := ⟨c3749M,
  GhostNGram.check_neverHalts c3749M c3749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3749t_closed)⟩
noncomputable def c3750M : Machine 4 := unpackMachine4 15618295277
noncomputable def c3750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc0333fc0033fcbff2c00c3f2f03703203c40303033c0cc3c73f2
noncomputable def c3750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3750t⟩
theorem c3750t_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750t.values = true := by
  decide +kernel
noncomputable def c3750 : VerifiedNonhalting4 := ⟨c3750M,
  GhostNGram.check_neverHalts c3750M c3750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3750t_closed)⟩
noncomputable def c3751M : Machine 4 := unpackMachine4 15746295277
noncomputable def c3751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340f1c3c4c0c00c000cc033c0c
noncomputable def c3751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fcff2c0c83f2cfcbff2
noncomputable def c3751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3751tl c3751tr
noncomputable def c3751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3751t⟩
theorem c3751tl_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751tl.values = true := by
  decide +kernel
theorem c3751tr_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751tr.values = true := by
  decide +kernel
theorem c3751t_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3751tl c3751tr (by decide +kernel) c3751tl_closed c3751tr_closed
noncomputable def c3751 : VerifiedNonhalting4 := ⟨c3751M,
  GhostNGram.check_neverHalts c3751M c3751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3751t_closed)⟩
noncomputable def c3752M : Machine 4 := unpackMachine4 15810295277
noncomputable def c3752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0d30c34f00d033c4c00d33034300c0f0303c30000c0303000cc000f1
noncomputable def c3752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc3cffccc0f30c3cf30c03f2cc00ccc3200334c03230ccb3c03
noncomputable def c3752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c3752tl c3752tr
noncomputable def c3752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c3752t⟩
theorem c3752tl_closed : every (GhostNGram.checkLocal c3752M c3752S 2) c3752tl.values = true := by
  decide +kernel
theorem c3752tr_closed : every (GhostNGram.checkLocal c3752M c3752S 2) c3752tr.values = true := by
  decide +kernel
theorem c3752t_closed : every (GhostNGram.checkLocal c3752M c3752S 2) c3752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c3752tl c3752tr (by decide +kernel) c3752tl_closed c3752tr_closed
noncomputable def c3752 : VerifiedNonhalting4 := ⟨c3752M,
  GhostNGram.check_neverHalts c3752M c3752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3752t_closed)⟩
noncomputable def c3753M : Machine 4 := unpackMachine4 16194295277
noncomputable def c3753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffff2cfc8ff230cfc32f03703203c40303033c0cc3c43f2
noncomputable def c3753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3753t⟩
theorem c3753t_closed : every (GhostNGram.checkLocal c3753M c3753S 1) c3753t.values = true := by
  decide +kernel
noncomputable def c3753 : VerifiedNonhalting4 := ⟨c3753M,
  GhostNGram.check_neverHalts c3753M c3753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3753t_closed)⟩
noncomputable def c3754M : Machine 4 := unpackMachine4 16258295277
noncomputable def c3754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccffffcb3f23fc8c33c0cb0f1f037c0c00c0c0c03c43f2
noncomputable def c3754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3754t⟩
theorem c3754t_closed : every (GhostNGram.checkLocal c3754M c3754S 1) c3754t.values = true := by
  decide +kernel
noncomputable def c3754 : VerifiedNonhalting4 := ⟨c3754M,
  GhostNGram.check_neverHalts c3754M c3754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3754t_closed)⟩
noncomputable def c3755M : Machine 4 := unpackMachine4 16450295277
noncomputable def c3755tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334f30d033c4f00d3fc34300c0f0303330000c003300fcc000f1
noncomputable def c3755tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc3cffcf3cf33f3cffcc03f2cc0ccc33233f34c03233ccb30f3
noncomputable def c3755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c3755tl c3755tr
noncomputable def c3755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3755t⟩
theorem c3755tl_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tl.values = true := by
  decide +kernel
theorem c3755tr_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tr.values = true := by
  decide +kernel
theorem c3755t_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c3755tl c3755tr (by decide +kernel) c3755tl_closed c3755tr_closed
noncomputable def c3755 : VerifiedNonhalting4 := ⟨c3755M,
  GhostNGram.check_neverHalts c3755M c3755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3755t_closed)⟩
noncomputable def c3756M : Machine 4 := unpackMachine4 16578295277
noncomputable def c3756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f13037c0d3033c0c00c000cc0300f1
noncomputable def c3756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33ffff20fcb3f23fc8c33
noncomputable def c3756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3756tl c3756tr
noncomputable def c3756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3756t⟩
theorem c3756tl_closed : every (GhostNGram.checkLocal c3756M c3756S 1) c3756tl.values = true := by
  decide +kernel
theorem c3756tr_closed : every (GhostNGram.checkLocal c3756M c3756S 1) c3756tr.values = true := by
  decide +kernel
theorem c3756t_closed : every (GhostNGram.checkLocal c3756M c3756S 1) c3756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3756tl c3756tr (by decide +kernel) c3756tl_closed c3756tr_closed
noncomputable def c3756 : VerifiedNonhalting4 := ⟨c3756M,
  GhostNGram.check_neverHalts c3756M c3756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3756t_closed)⟩
noncomputable def c3757M : Machine 4 := unpackMachine4 15426295297
noncomputable def c3757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffff2cfc8ff2c00f0f1f037c0c00c0c0c03c43f2
noncomputable def c3757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3757t⟩
theorem c3757t_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757t.values = true := by
  decide +kernel
noncomputable def c3757 : VerifiedNonhalting4 := ⟨c3757M,
  GhostNGram.check_neverHalts c3757M c3757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3757t_closed)⟩
noncomputable def c3758M : Machine 4 := unpackMachine4 15554295297
noncomputable def c3758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc0333ffff2cfc8ff2c00f032f03403203c40303033c0cc3c43f2
noncomputable def c3758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3758t⟩
theorem c3758t_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758t.values = true := by
  decide +kernel
noncomputable def c3758 : VerifiedNonhalting4 := ⟨c3758M,
  GhostNGram.check_neverHalts c3758M c3758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3758t_closed)⟩
noncomputable def c3759M : Machine 4 := unpackMachine4 15618295297
noncomputable def c3759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff000cff2ffcb0030fcb0f1f037c0c00c0c0c03c73f2
noncomputable def c3759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3759t⟩
theorem c3759t_closed : every (GhostNGram.checkLocal c3759M c3759S 1) c3759t.values = true := by
  decide +kernel
noncomputable def c3759 : VerifiedNonhalting4 := ⟨c3759M,
  GhostNGram.check_neverHalts c3759M c3759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3759t_closed)⟩
noncomputable def c3760M : Machine 4 := unpackMachine4 15746295297
noncomputable def c3760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0ccff03343f2c00c0f1f03433000c0c303033f0d
noncomputable def c3760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3760t⟩
theorem c3760t_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760t.values = true := by
  decide +kernel
noncomputable def c3760 : VerifiedNonhalting4 := ⟨c3760M,
  GhostNGram.check_neverHalts c3760M c3760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3760t_closed)⟩
noncomputable def c3761M : Machine 4 := unpackMachine4 16066295297
noncomputable def c3761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1033c4300cccfc33ff00f0303f30cc3c00330000c330300ccc33cf0
noncomputable def c3761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc3cff300ccc33333cccc3cd33f34c0cd3cc34ff0d0333403f2
noncomputable def c3761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c3761tl c3761tr
noncomputable def c3761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3761t⟩
theorem c3761tl_closed : every (GhostNGram.checkLocal c3761M c3761S 2) c3761tl.values = true := by
  decide +kernel
theorem c3761tr_closed : every (GhostNGram.checkLocal c3761M c3761S 2) c3761tr.values = true := by
  decide +kernel
theorem c3761t_closed : every (GhostNGram.checkLocal c3761M c3761S 2) c3761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c3761tl c3761tr (by decide +kernel) c3761tl_closed c3761tr_closed
noncomputable def c3761 : VerifiedNonhalting4 := ⟨c3761M,
  GhostNGram.check_neverHalts c3761M c3761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3761t_closed)⟩
noncomputable def c3762M : Machine 4 := unpackMachine4 16194295297
noncomputable def c3762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffff2cfc8ff2c0cfc32f034c3203c40303033c0cc3c43f2
noncomputable def c3762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3762t⟩
theorem c3762t_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762t.values = true := by
  decide +kernel
noncomputable def c3762 : VerifiedNonhalting4 := ⟨c3762M,
  GhostNGram.check_neverHalts c3762M c3762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3762t_closed)⟩
noncomputable def c3763M : Machine 4 := unpackMachine4 16258295297
noncomputable def c3763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccffc0ccff2ffc8c330fcb0f1f037c0c00c0c0c03c73f2
noncomputable def c3763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3763t⟩
theorem c3763t_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763t.values = true := by
  decide +kernel
noncomputable def c3763 : VerifiedNonhalting4 := ⟨c3763M,
  GhostNGram.check_neverHalts c3763M c3763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3763t_closed)⟩
noncomputable def c3764M : Machine 4 := unpackMachine4 16386295297
noncomputable def c3764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d3c300f1f034ff000c033033c0c0c
noncomputable def c3764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3cf3f333ff0330f37fcd0fcb333
noncomputable def c3764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3764tl c3764tr
noncomputable def c3764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3764t⟩
theorem c3764tl_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764tl.values = true := by
  decide +kernel
theorem c3764tr_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764tr.values = true := by
  decide +kernel
theorem c3764t_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3764tl c3764tr (by decide +kernel) c3764tl_closed c3764tr_closed
noncomputable def c3764 : VerifiedNonhalting4 := ⟨c3764M,
  GhostNGram.check_neverHalts c3764M c3764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3764t_closed)⟩
noncomputable def c3765M : Machine 4 := unpackMachine4 16578295297
noncomputable def c3765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcd3c300f100c0c0c0c33c0d
noncomputable def c3765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff333fc3ff33cc3f3c0cc0f3c3cf3f3
noncomputable def c3765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3765tl c3765tr
noncomputable def c3765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3765t⟩
theorem c3765tl_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765tl.values = true := by
  decide +kernel
theorem c3765tr_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765tr.values = true := by
  decide +kernel
theorem c3765t_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3765tl c3765tr (by decide +kernel) c3765tl_closed c3765tr_closed
noncomputable def c3765 : VerifiedNonhalting4 := ⟨c3765M,
  GhostNGram.check_neverHalts c3765M c3765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3765t_closed)⟩
noncomputable def c3766M : Machine 4 := unpackMachine4 15362295337
noncomputable def c3766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0343f2303003000300f1
noncomputable def c3766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3766t⟩
theorem c3766t_closed : every (GhostNGram.checkLocal c3766M c3766S 1) c3766t.values = true := by
  decide +kernel
noncomputable def c3766 : VerifiedNonhalting4 := ⟨c3766M,
  GhostNGram.check_neverHalts c3766M c3766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3766t_closed)⟩
noncomputable def c3767M : Machine 4 := unpackMachine4 15362295357
noncomputable def c3767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0343f203c4030303000d
noncomputable def c3767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3767t⟩
theorem c3767t_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767t.values = true := by
  decide +kernel
noncomputable def c3767 : VerifiedNonhalting4 := ⟨c3767M,
  GhostNGram.check_neverHalts c3767M c3767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3767t_closed)⟩
noncomputable def c3768M : Machine 4 := unpackMachine4 15365495377
noncomputable def c3768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc800e03c40303033c0d
noncomputable def c3768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3768t⟩
theorem c3768t_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768t.values = true := by
  decide +kernel
noncomputable def c3768 : VerifiedNonhalting4 := ⟨c3768M,
  GhostNGram.check_neverHalts c3768M c3768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3768t_closed)⟩
noncomputable def c3769M : Machine 4 := unpackMachine4 15368695377
noncomputable def c3769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c700d0cc7f3103c4c0c00c433000c0c303cc3c31
noncomputable def c3769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfccff3338fce30fc0f20fc80cdcc37f0dc33400e
noncomputable def c3769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3769tl c3769tr
noncomputable def c3769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3769t⟩
theorem c3769tl_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769tl.values = true := by
  decide +kernel
theorem c3769tr_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769tr.values = true := by
  decide +kernel
theorem c3769t_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3769tl c3769tr (by decide +kernel) c3769tl_closed c3769tr_closed
noncomputable def c3769 : VerifiedNonhalting4 := ⟨c3769M,
  GhostNGram.check_neverHalts c3769M c3769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3769t_closed)⟩
noncomputable def c3770M : Machine 4 := unpackMachine4 15381495377
noncomputable def c3770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc800e03c40303033c0d
noncomputable def c3770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3770t⟩
theorem c3770t_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770t.values = true := by
  decide +kernel
noncomputable def c3770 : VerifiedNonhalting4 := ⟨c3770M,
  GhostNGram.check_neverHalts c3770M c3770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3770t_closed)⟩
noncomputable def c3771M : Machine 4 := unpackMachine4 15384695377
noncomputable def c3771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c340f1f3c7ff100c7c3100c0c0c3c33f31
noncomputable def c3771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcfce30fcf3f0fc800ef337fcd03c8cce
noncomputable def c3771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3771tl c3771tr
noncomputable def c3771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3771t⟩
theorem c3771tl_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771tl.values = true := by
  decide +kernel
theorem c3771tr_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771tr.values = true := by
  decide +kernel
theorem c3771t_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3771tl c3771tr (by decide +kernel) c3771tl_closed c3771tr_closed
noncomputable def c3771 : VerifiedNonhalting4 := ⟨c3771M,
  GhostNGram.check_neverHalts c3771M c3771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3771t_closed)⟩
noncomputable def c3772M : Machine 4 := unpackMachine4 15397495377
noncomputable def c3772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8cfffc340cd0fc8c0c03c433000c0c303cc3c0d
noncomputable def c3772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3772t⟩
theorem c3772t_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772t.values = true := by
  decide +kernel
noncomputable def c3772 : VerifiedNonhalting4 := ⟨c3772M,
  GhostNGram.check_neverHalts c3772M c3772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3772t_closed)⟩
noncomputable def c3773M : Machine 4 := unpackMachine4 15413495377
noncomputable def c3773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcbccdff3403ef0340f10fc4c0c00c00f03c33f0d
noncomputable def c3773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3773t⟩
theorem c3773t_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773t.values = true := by
  decide +kernel
noncomputable def c3773 : VerifiedNonhalting4 := ⟨c3773M,
  GhostNGram.check_neverHalts c3773M c3773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3773t_closed)⟩
noncomputable def c3774M : Machine 4 := unpackMachine4 15416695377
noncomputable def c3774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc803e03c40303033c0d
noncomputable def c3774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3774t⟩
theorem c3774t_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774t.values = true := by
  decide +kernel
noncomputable def c3774 : VerifiedNonhalting4 := ⟨c3774M,
  GhostNGram.check_neverHalts c3774M c3774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3774t_closed)⟩
noncomputable def c3775M : Machine 4 := unpackMachine4 15419895377
noncomputable def c3775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0df337cf1ffc7c0df0c7f3100c0c0c3c300f1
noncomputable def c3775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff33f83fe03c83f200f8ffe
noncomputable def c3775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3775tl c3775tr
noncomputable def c3775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3775t⟩
theorem c3775tl_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tl.values = true := by
  decide +kernel
theorem c3775tr_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tr.values = true := by
  decide +kernel
theorem c3775t_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3775tl c3775tr (by decide +kernel) c3775tl_closed c3775tr_closed
noncomputable def c3775 : VerifiedNonhalting4 := ⟨c3775M,
  GhostNGram.check_neverHalts c3775M c3775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3775t_closed)⟩
noncomputable def c3776M : Machine 4 := unpackMachine4 15368695397
noncomputable def c3776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2033803f03c400d00c0c0c30c7c0d
noncomputable def c3776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3776t⟩
theorem c3776t_closed : every (GhostNGram.checkLocal c3776M c3776S 1) c3776t.values = true := by
  decide +kernel
noncomputable def c3776 : VerifiedNonhalting4 := ⟨c3776M,
  GhostNGram.check_neverHalts c3776M c3776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3776t_closed)⟩
noncomputable def c3777M : Machine 4 := unpackMachine4 15375095397
noncomputable def c3777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc80ce00fc0f100c0c0c30c7c0d
noncomputable def c3777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3777t⟩
theorem c3777t_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777t.values = true := by
  decide +kernel
noncomputable def c3777 : VerifiedNonhalting4 := ⟨c3777M,
  GhostNGram.check_neverHalts c3777M c3777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3777t_closed)⟩
noncomputable def c3778M : Machine 4 := unpackMachine4 15381495397
noncomputable def c3778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfffc343f20338f3103c4c0c00c033030c7c0d
noncomputable def c3778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3778t⟩
theorem c3778t_closed : every (GhostNGram.checkLocal c3778M c3778S 1) c3778t.values = true := by
  decide +kernel
noncomputable def c3778 : VerifiedNonhalting4 := ⟨c3778M,
  GhostNGram.check_neverHalts c3778M c3778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3778t_closed)⟩
noncomputable def c3779M : Machine 4 := unpackMachine4 15384695397
noncomputable def c3779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d0c37cf1fcc40f1ffc7c310cc4f0c00c0c0c30c4f31
noncomputable def c3779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff00fcc3f3cfc0ce33380f2f337fcd0fc8fce
noncomputable def c3779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3779tl c3779tr
noncomputable def c3779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3779t⟩
theorem c3779tl_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779tl.values = true := by
  decide +kernel
theorem c3779tr_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779tr.values = true := by
  decide +kernel
theorem c3779t_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3779tl c3779tr (by decide +kernel) c3779tl_closed c3779tr_closed
noncomputable def c3779 : VerifiedNonhalting4 := ⟨c3779M,
  GhostNGram.check_neverHalts c3779M c3779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3779t_closed)⟩
noncomputable def c3780M : Machine 4 := unpackMachine4 15397495397
noncomputable def c3780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc80fe00fc0f100c0c0c30c7c0d
noncomputable def c3780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3780t⟩
theorem c3780t_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780t.values = true := by
  decide +kernel
noncomputable def c3780 : VerifiedNonhalting4 := ⟨c3780M,
  GhostNGram.check_neverHalts c3780M c3780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3780t_closed)⟩
noncomputable def c3781M : Machine 4 := unpackMachine4 15407095397
noncomputable def c3781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ffc3ff3f80fe33f803ff037c3103c7c0c00c0c0c30c43f2
noncomputable def c3781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3781t⟩
theorem c3781t_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781t.values = true := by
  decide +kernel
noncomputable def c3781 : VerifiedNonhalting4 := ⟨c3781M,
  GhostNGram.check_neverHalts c3781M c3781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3781t_closed)⟩
noncomputable def c3782M : Machine 4 := unpackMachine4 15413495397
noncomputable def c3782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4f3103c4f0c00c03f03030c31
noncomputable def c3782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc03f33fc3f2fc37ccdff340fe
noncomputable def c3782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3782tl c3782tr
noncomputable def c3782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3782t⟩
theorem c3782tl_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tl.values = true := by
  decide +kernel
theorem c3782tr_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tr.values = true := by
  decide +kernel
theorem c3782t_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3782tl c3782tr (by decide +kernel) c3782tl_closed c3782tr_closed
noncomputable def c3782 : VerifiedNonhalting4 := ⟨c3782M,
  GhostNGram.check_neverHalts c3782M c3782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3782t_closed)⟩
noncomputable def c3783M : Machine 4 := unpackMachine4 15416695397
noncomputable def c3783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc03f33fc3f2f337fcd03fbc0d03c43f130c40303030f0c3cc7f0d
noncomputable def c3783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3783t⟩
theorem c3783t_closed : every (GhostNGram.checkLocal c3783M c3783S 1) c3783t.values = true := by
  decide +kernel
noncomputable def c3783 : VerifiedNonhalting4 := ⟨c3783M,
  GhostNGram.check_neverHalts c3783M c3783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3783t_closed)⟩
noncomputable def c3784M : Machine 4 := unpackMachine4 15419895397
noncomputable def c3784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc80fe00fc0f100c0c0c30c7c0d
noncomputable def c3784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3784t⟩
theorem c3784t_closed : every (GhostNGram.checkLocal c3784M c3784S 1) c3784t.values = true := by
  decide +kernel
noncomputable def c3784 : VerifiedNonhalting4 := ⟨c3784M,
  GhostNGram.check_neverHalts c3784M c3784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3784t_closed)⟩
noncomputable def c3785M : Machine 4 := unpackMachine4 15362295437
noncomputable def c3785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c3785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffffcd0fc8cfff3343cdf037f0d3334fcd
noncomputable def c3785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3785tl c3785tr
noncomputable def c3785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3785t⟩
theorem c3785tl_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785tl.values = true := by
  decide +kernel
theorem c3785tr_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785tr.values = true := by
  decide +kernel
theorem c3785t_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3785tl c3785tr (by decide +kernel) c3785tl_closed c3785tr_closed
noncomputable def c3785 : VerifiedNonhalting4 := ⟨c3785M,
  GhostNGram.check_neverHalts c3785M c3785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3785t_closed)⟩
noncomputable def c3786M : Machine 4 := unpackMachine4 15554295477
noncomputable def c3786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333ffff2cfc8ff2300fc32f03703203c403030f3c3cc3c43f2
noncomputable def c3786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3786t⟩
theorem c3786t_closed : every (GhostNGram.checkLocal c3786M c3786S 1) c3786t.values = true := by
  decide +kernel
noncomputable def c3786 : VerifiedNonhalting4 := ⟨c3786M,
  GhostNGram.check_neverHalts c3786M c3786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3786t_closed)⟩
noncomputable def c3787M : Machine 4 := unpackMachine4 15618295477
noncomputable def c3787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333fc0033fcbff2c00c3f2f037c3203c403030f3c3cc3c73f2
noncomputable def c3787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3787t⟩
theorem c3787t_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787t.values = true := by
  decide +kernel
noncomputable def c3787 : VerifiedNonhalting4 := ⟨c3787M,
  GhostNGram.check_neverHalts c3787M c3787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3787t_closed)⟩
noncomputable def c3788M : Machine 4 := unpackMachine4 15746295477
noncomputable def c3788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f00c0f100c0c3cf0f3c0d
noncomputable def c3788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3788t⟩
theorem c3788t_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788t.values = true := by
  decide +kernel
noncomputable def c3788 : VerifiedNonhalting4 := ⟨c3788M,
  GhostNGram.check_neverHalts c3788M c3788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3788t_closed)⟩
noncomputable def c3789M : Machine 4 := unpackMachine4 15810295477
noncomputable def c3789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccff30cbc320fc80f13034c3c00c003cf0f3c0d
noncomputable def c3789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3789t⟩
theorem c3789t_closed : every (GhostNGram.checkLocal c3789M c3789S 1) c3789t.values = true := by
  decide +kernel
noncomputable def c3789 : VerifiedNonhalting4 := ⟨c3789M,
  GhostNGram.check_neverHalts c3789M c3789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3789t_closed)⟩
noncomputable def c3790M : Machine 4 := unpackMachine4 16194295477
noncomputable def c3790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f0cc0f100c0c3cf0f3c0d
noncomputable def c3790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3790t⟩
theorem c3790t_closed : every (GhostNGram.checkLocal c3790M c3790S 1) c3790t.values = true := by
  decide +kernel
noncomputable def c3790 : VerifiedNonhalting4 := ⟨c3790M,
  GhostNGram.check_neverHalts c3790M c3790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3790t_closed)⟩
noncomputable def c3791M : Machine 4 := unpackMachine4 16258295477
noncomputable def c3791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f0cc0f100c0c3cf0f3c0d
noncomputable def c3791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3791t⟩
theorem c3791t_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791t.values = true := by
  decide +kernel
noncomputable def c3791 : VerifiedNonhalting4 := ⟨c3791M,
  GhostNGram.check_neverHalts c3791M c3791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3791t_closed)⟩
noncomputable def c3792M : Machine 4 := unpackMachine4 16578295477
noncomputable def c3792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3f2f0cccff03c7c0d00c0c3cf0f3c32
noncomputable def c3792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3792t⟩
theorem c3792t_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792t.values = true := by
  decide +kernel
noncomputable def c3792 : VerifiedNonhalting4 := ⟨c3792M,
  GhostNGram.check_neverHalts c3792M c3792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3792t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
