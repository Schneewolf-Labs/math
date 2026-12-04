import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part055
noncomputable def c127M : Machine 4 := unpackMachine4 5870061207
noncomputable def c127tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c127tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c127tll c127tlr
noncomputable def c127trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfe3ffbffe30fbc3e3ff7ffd3008cfe
noncomputable def c127trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3f3cff03c0cff0cc00fc03f0cf
noncomputable def c127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c127trl c127trr
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127tll_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tll.values = true := by
  decide +kernel
theorem c127tlr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tlr.values = true := by
  decide +kernel
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c127tll c127tlr (by decide +kernel) c127tll_closed c127tlr_closed
theorem c127trl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127trl.values = true := by
  decide +kernel
theorem c127trr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127trr.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c127trl c127trr (by decide +kernel) c127trl_closed c127trr_closed
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 9710061207
noncomputable def c128tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1ff3000031003c7f30000003f000ff003f0c0
noncomputable def c128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f4333d3ccf43c3d000f4303d3c0f4fc3d
noncomputable def c128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c128tll c128tlr
noncomputable def c128trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfe0c0f83c3e0c3f83002033f43cfd00ff43c02
noncomputable def c128trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cf30f3c33cf00f3c0ccfc333ccccfc0f
noncomputable def c128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c128trl c128trr
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c128t⟩
theorem c128tll_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tll.values = true := by
  decide +kernel
theorem c128tlr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlr.values = true := by
  decide +kernel
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c128tll c128tlr (by decide +kernel) c128tll_closed c128tlr_closed
theorem c128trl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trl.values = true := by
  decide +kernel
theorem c128trr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trr.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c128trl c128trr (by decide +kernel) c128trl_closed c128trr_closed
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 12270061207
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33d3c0f4fc3d03fc40031003c4003dfc303fc00fcc03f0000000030000f003fcc0
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfccf0cc3cf0cf3ccccf0333f0cc0c0f0cff8303e0f0f830020f3f403fd0f0080033
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 16110061207
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f40f10fc40310003c00f0c403d
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffef0cfc3ff008c3e3ff7ffd3008cfe
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 17390061207
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfdf0f40fdf3f43f100f40310003c0003c4c3d
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffffffbc33f0fccfef3f8c3e300bc02f0f8ffe
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 18670061207
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fd03c43f10003c0000c403d
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcff30f8cfe3ff7ffd3008ffe
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 22510061207
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fd03c43f10003c0000c403d
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcff30f8cfe3ff7ffd3008ffe
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 23790061207
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdf0f40fd33f43f100f40310003c0003c4c3d
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfefff4c0230f8ffe
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 1070061227
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3ef0fb03df3c403d300b0f1c0c40f1f330000c030ccc00c4cf1
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 1070061327
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f0230fbc3300f403103c4ccc000030c3f30c02
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1070061347
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f0230fbc330cf40f100f4fcc0000ccc00c4c02
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1070061367
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203c403d3008fcc0000ccc0f30031
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3330f833e3cfbf33
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1070061527
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf433103c403d0ff0ffc00003c033f0031
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccc3e3c08cc23f08f3e
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 18046061207
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffdf3f43fd03f4c3df0f4cfd0fc7c3103c4031000300030c403d
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fcffef00cc3e300bc0233fbc3f
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 18686061207
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfdf0f40fdf3f43f100f40310003c0003c4c3d
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3330fccfe3008c3e3ffbc3f
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 7745277447
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f40c3d0f0c43331000f400310c0c4003c000000300030f00c31
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf3c308fcc20030cfc020cc08f0020ccf430020f008f302
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 10305277447
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f43c3d0ccc4003d0c0f43031030c40c3c00000003c000c43c31
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf3c308fcc20030c03020cc083c020c008f0023f008f302
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 24385277447
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0ff300bc02030cc3100f40fc000003c00c4c3d
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 10305277487
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d00f703d30c4031c0c4f310cf003cc0f33000003000c30333c
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc30cf03030ccc3f308f02fc08302300bc02cc08c03
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 71677547
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4031000003cc0f3031
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330fc0ec0f4c0230380c3
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 78077547
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4031000003cc0f3031
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330fc0ec0f4c02303b003
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 7911677207
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f4333d000f4303d030f40c310f0c400310000003000c0c43331
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf000f80c3e0030cf3023c308fc023c0083c020cc08fcc2
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 7918077207
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c02c008c0230f403dc0f4f3d30c4031c0c730000003003c00f31
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf330c0cf030cc033c0f0c30cf803ec0fb0c23c0bf02f30b33e
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 10945277227
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf403130c4f31c300c0c0003000cc00f0c
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc0bcc203cc3023cf4c02f008f02
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 23745277227
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d30f433100c4c313cc73c030333000003000c300f0c
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0f08fc2ff0bf02330bc023cf4c023c0bcc2
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 705277247
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf330080f3c3cf03100f7c0c0000c0c00c703d
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 8385277267
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4f3100f4c3d3c3003100003003030c31
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc30bcc203ccf02300bc02cc0bf02
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 9665277267
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf4f3100f4c3d00c4c310000c0c3c30331
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc2f3080f33c0bf02300bc02cc0b0c2
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 10945277267
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00803d30f4f3d00c4c310000c0c3c30f31
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc30bcc203ccf02f008302cc0bf02
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 12225277267
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf4f3100f4c3d3c300310000cc03030c31
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc20ccc0f33c0bf02300bc02cc0b0c2
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 21185277267
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dc008c3d3cc403d0cf403130c4c0c00003c03c30331
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ffcf08fc2ff0b0c23308f02f00b302fc0bcc2
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 23745277267
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3002300833d00f4c3d3cf4c310cc4f0c0000c0c00c4f31
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ffcf08fc2ff08cc2f30bf02cc08f02c3083c2
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 705277287
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccc02c0cf0f300f4031c0c4c0c0000c00f03303d
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 10945277427
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3c080f33008c3d3cf430200c4c3c3cf3f000003c00f30003d
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 23745277427
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3c00c4331f303fc00003c00fc00c3c
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08fc203ccf020cf4f3d3008cc2
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 12225277447
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f4fc3d3ccc4003d3c0f400313c0c4303c0000033000f0f0fc31
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf030cc00f300c3ff302fc3083c020c00bf002ff00bfcc2
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 22465277447
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4003d3c0f4f0fd0fff0003100000303c0cff0f031
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff03fcc30ff0cffff00203ff4fffd0c00800f3
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 25025277447
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f403d30f7c3d3ff00310000c3c33f3c31
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0ff300bc0203cccff
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 8385277467
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff3080f33c08c02f00bf0230f403100f4c3c00003003cf0f3d
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 9665277467
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403d30f40310000c3c3cf0331
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc203cff02300bc023c08cc2
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 10945277467
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff3080f33c0bc020c0bf023cf403d30f4f3c0000c3c00c4c02
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 12225277467
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403d30f4f3c0000cc030f0031
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303cff02300bc023c0bcc2
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 21185277467
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf403d30f433d3cf003100003c030f0331
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f0bfc203cccc2f008f02fc0bcc2
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 23745277467
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3d0cf4f3d00c43310000c3c3cf003d
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f0bfc203cfcc23c0bf0233083c2
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 12292477207
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c70c00003000cc00031
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bf3d300bc3d33c403d30f4f3d
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c171tll c171tlr
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0ff03c30ffc3c00f0ccc0f3fc3bf02f30bc0e00ccc0f
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 12324477207
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08c02f008f3d30f7c3dfcf4cf130c4f31f300000f003f0000c403d
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c33303cff3ef30bc3e00ccc0f
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 8516477207
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4c313cc403dcc030c000030000c00031
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e03cff02300bc023c0bcc2
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 9796477207
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf43313cc403dc3000310003000cc00c31
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0e3c380f3fc08cc2300bc023c0bcc2
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 11076477207
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4f3100f4c3dc3000310003000cc00c31
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e03cff02f0083023c0bcc2
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 12356477207
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf4f3100f4c3dc3000310003000cc00c31
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf0e0ccc0f3330bcc2f008f02fc08c0e
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 21316477207
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d0cf4f3130c433100f43c0cf033000003000c300031
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ffff08c0e3c38cc2f308f02300bc02fc08fc2
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 23876477207
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf403d0cc4f3130f73c000c73000003000c300c31
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ffff08c0e3c3bcc20f0bf02f008f023308fc2
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 839677207
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0380f3c3cf03d300b031000003100f4c0e
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 8522877207
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3d3cf700230c4f31000030000c403d
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e03cf0c2cc08f02fc0bcc2
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 21322877207
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f008f3d30f433dc0083313cc403100003c030c403d
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ffff08c0e3c3bcc2cf0b0c23c0bf023308fc2
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 846077207
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3f03b033c3cf03d300b031000003100f4c0e
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 8548477207
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f33c08f3d3008c3e00f7cc000c43000003c00fc00c3d
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 9828477207
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f433100f7cc00003c00fc00031
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03cccc23cf4c023c08c3e
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 11108477207
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f33c08c020c08c3e30f403100f7f000003c00f300f3d
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 12388477207
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403d30f7cc00003c00fc00031
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303ccc3e3008f023308f3e
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 21348477207
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40310cc403df3003c00003c00fc03fc0
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f8f3e03cccc23cf4c023c08fc2
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 23908477207
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf433100f4c3df303fc00003c00fc00031
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f8f3e03cc3c23008f023308fc2
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 8554877207
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f3f308f02fc08c3e3008c3d3cf4031000030000f7c02
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 21354877207
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00833d3cf4c020cc403d00003c000c4c3d
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f8f3e03ccfc2fc08cc2f30bfc2
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 8577277447
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d3cc403d30f4031000030000f0c31
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3fcc2f008f02fc080f3
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1092477227
noncomputable def c192tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d0b21f583cc42c87d60f005c000883cb2f000220f30bc000883c5e200002482d0b000883c0000000040216800009202e20000248310b000883c
noncomputable def c192tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5e20043ed530bc55f583c85a0043ed50b88010fb54c42d57d60f005c55f583cb2f087d60f30bc21f583cb42d57d60f2cbc55f583c
noncomputable def c192tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24731670588) c192tlll c192tllr
noncomputable def c192tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc42c0021eb400021f5795000157d5e56d0b00087ad0000879ca0400055e72812e20fabed517883eafb5400000008a040000008795
noncomputable def c192tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17157d5eb70bc21f57adb42d57d5eb710b55f57adc42c87d5eb405c21f57adb2f00021eb70bc00087adb42c87d5eb6cbc21f57ad
noncomputable def c192tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24696096685) c192tlrl c192tlrr
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295725751124) c192tll c192tlr
noncomputable def c192trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cbc55ed5c1c2f157b5706d0b55ed5c1c42d57b570405c55ed5c1017087b5706cbc21ed5c1c2f157d5eb6d0b21ed5c1c42c87b57070bc21ed5c1
noncomputable def c192trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5e16043f0d8002beafc1e8596043f0d8b85810fc36c2f00049704002800040ac42c004970405c00125c1b2f00049704002810fc1e
noncomputable def c192trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3095329318337) c192trll c192trlr
noncomputable def c192trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5e20043db6c0003eaf38385a0043db6cb88010f6db2e160001129785800044a2e16fabf0d9785beafc3685960001128000010f383
noncomputable def c192trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5e16fabeb8c002beafae38596fabeb8cb85beafae38596043eb8cb85810fae32e20fabdb6d7883eaf6db000a043eb8d785810fae3
noncomputable def c192trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295725749979) c192trrl c192trrr
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295054662710) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3074212976557) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2afaa1f57d5e043c0040000), (unpackWindows 13 3 5 0x6178b2f002e310b5a165e205c421682f0b2e170b2c0028000), c192t⟩
theorem c192tlll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlll.values = true := by
  decide +kernel
theorem c192tllr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tllr.values = true := by
  decide +kernel
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24731670588) c192tlll c192tllr (by decide +kernel) c192tlll_closed c192tllr_closed
theorem c192tlrl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlrl.values = true := by
  decide +kernel
theorem c192tlrr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlrr.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24696096685) c192tlrl c192tlrr (by decide +kernel) c192tlrl_closed c192tlrr_closed
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295725751124) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trll.values = true := by
  decide +kernel
theorem c192trlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trlr.values = true := by
  decide +kernel
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3095329318337) c192trll c192trlr (by decide +kernel) c192trll_closed c192trlr_closed
theorem c192trrl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trrl.values = true := by
  decide +kernel
theorem c192trrr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trrr.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295725749979) c192trrl c192trrr (by decide +kernel) c192trrl_closed c192trrr_closed
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295054662710) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3074212976557) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 1092477247
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc4f3f130fc7c3f10cfc7003100fc7c00c00000c00c000c703f1
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3f03cff0ce003cf00f30c33b30ce000f7003d0c008f0ce
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1092477267
noncomputable def c194tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16936cdcd28ba41b3734a3a906cdcd28ea00107340000000040005a0008734a2e80041cd005a41b3734
noncomputable def c194tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1680041ab400041b3695000136cda540004da7281a3a936cdcd000000022810000869ca040000008695
noncomputable def c194tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798789539636) c194tlll c194tllr
noncomputable def c194tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16800416e68ba4db36ada3a936cdab68ea41b36ada3a80041ab405a41b36ada2e906cdab405a4db36ad
noncomputable def c194tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000102a8ba4db35b9a3a936cd6e68ea41b35b9a3a800416e405a41b35b9a2e906cd6e405a4db35b9
noncomputable def c194tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798708131257) c194tlrl c194tlrr
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798708131501) c194tll c194tlr
noncomputable def c194trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d1608369397470000842751c00021097458000842000ad9b6878b4700008222d160002109d458000842
noncomputable def c194trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d1cd9b6939745b66da4e7516d9b6939d47020da4e75160836938b47020da4e5d1c0836938b45b66da4e
noncomputable def c194trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599206382158) c194trll c194trlr
noncomputable def c194trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d1c083674d745820d9d37516083674c002820d9d3751cd9b6938000010d3830000d9b4e0cb45820d9d3
noncomputable def c194trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x751cd9b674cb47366d9d35d1cd9b674d745b66d9d3751c083674c002b66d9d32d16d9b674dd45b66d9d3
noncomputable def c194trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599609035219) c194trrl c194trrr
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599663954510) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672193054) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b6706cc008366d041a04340040000), (unpackWindows 11 3 5 0x147528ba00b4751cba38b473a8b5d165a2c0028000), c194t⟩
theorem c194tlll_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tlll.values = true := by
  decide +kernel
theorem c194tllr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tllr.values = true := by
  decide +kernel
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798789539636) c194tlll c194tllr (by decide +kernel) c194tlll_closed c194tllr_closed
theorem c194tlrl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tlrl.values = true := by
  decide +kernel
theorem c194tlrr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tlrr.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798708131257) c194tlrl c194tlrr (by decide +kernel) c194tlrl_closed c194tlrr_closed
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798708131501) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trll_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trll.values = true := by
  decide +kernel
theorem c194trlr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trlr.values = true := by
  decide +kernel
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599206382158) c194trll c194trlr (by decide +kernel) c194trll_closed c194trlr_closed
theorem c194trrl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trrl.values = true := by
  decide +kernel
theorem c194trrr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trrr.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599609035219) c194trrl c194trrr (by decide +kernel) c194trrl_closed c194trrr_closed
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599663954510) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672193054) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1092477327
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f4c0233380310000c00c0303f1
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 1092477367
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0233383f1000300c00c403d
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 1092477387
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310fc70cc000300ccc333cc
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3303ccfce3008f023338c33
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 1092477467
noncomputable def c198tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21a7281016905cded005a4d737b400000008a068fa4d737ac000000004028fa00107aca3e905cdeb005a00087b4
noncomputable def c198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16935cd6f405a41735bda3e905cd6f405a00105bd00000021a540004173695000135cda568fa00105bd
noncomputable def c198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81425025) c198tll c198tlr
noncomputable def c198trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d1eb9ae938b47820ba4e7d1e082e938b478000822000a0001028002810da1e000ab9b6879f478000842
noncomputable def c198trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d1eb9ae74c002ae6b9d32d1eb9ae74cb47820b9d300000434e0c0002e6d383000a082e74df47820b9d3
noncomputable def c198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149545589326) c198trl c198trr
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2815969146301) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d7382e60041736810d5cd6082c0040000), (unpackWindows 6 3 5 0x28fa00b47d1e5a3c0028000), c198t⟩
theorem c198tll_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tll.values = true := by
  decide +kernel
theorem c198tlr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tlr.values = true := by
  decide +kernel
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81425025) c198tll c198tlr (by decide +kernel) c198tll_closed c198tlr_closed
theorem c198trl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198trl.values = true := by
  decide +kernel
theorem c198trr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198trr.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149545589326) c198trl c198trr (by decide +kernel) c198trl_closed c198trr_closed
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2815969146301) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 1092477527
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33380f30cf4c023c080310fc703c0000cc0ccf003d
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 1092477567
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33380f33008f0233083f100f733c000303c00c433d
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 1092477587
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f33f38c0233380f300f40310fc70fc000303ccff03fd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 1095677207
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f33f38c0233380f30ff703dc3f43f1000003100f73fd
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 1098877207
noncomputable def c203tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x168003a2c40003973595000135cd6540004d672810000000040000000022810000859ca040000008595
noncomputable def c203tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16800397168ca4d738b1a46935ce2c691a39738b1a468003a2c405a39738b1a328e5ce2c405a4d738b1
noncomputable def c203tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2803003091121) c203tlll c203tllr
noncomputable def c203tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000102a8ca4d735c5a46935cd71691a39735c5a468003971405a39735c5a328e5cd71405a4d735c5
noncomputable def c203tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa468e5cd8b805a397362ea328e5cd8ba8ca000e62e000ab9ae878b460000722016800218ba91a000e62e
noncomputable def c203tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672184862) c203tlrl c203tlrr
noncomputable def c203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2803003090373) c203tll c203tlr
noncomputable def c203trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d18072e939948800073a8d220001cea346000073aa32935cd8ba91a4d7362e65180001ce8b48800073a
noncomputable def c203trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d22b9ae9399462e6ba4e8d18b9ae93a34881cba4e8d18072e938b4881cba4e6522072e938b462e6ba4e
noncomputable def c203trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736779283022) c203trll c203trlr
noncomputable def c203trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d22072e74d94601cb9d38d18072e74c00281cb9d38d22b9ae938000010b3830000b9ace0cb4601cb9d3
noncomputable def c203trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d22b9ae74cb48ae6b9d36522b9ae74d9462e6b9d38d22072e74c002ae6b9d32d18b9ae74e3462e6b9d3
noncomputable def c203trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737450371539) c203trrl c203trrr
noncomputable def c203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737497164366) c203trl c203trr
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24240404014) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ae6e5cc0072e6b0396042c0040000), (unpackWindows 11 3 5 0x148d28ca00b48d22ca44b48c68c65185a300028000), c203t⟩
theorem c203tlll_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tlll.values = true := by
  decide +kernel
theorem c203tllr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tllr.values = true := by
  decide +kernel
theorem c203tll_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2803003091121) c203tlll c203tllr (by decide +kernel) c203tlll_closed c203tllr_closed
theorem c203tlrl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tlrl.values = true := by
  decide +kernel
theorem c203tlrr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tlrr.values = true := by
  decide +kernel
theorem c203tlr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672184862) c203tlrl c203tlrr (by decide +kernel) c203tlrl_closed c203tlrr_closed
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2803003090373) c203tll c203tlr (by decide +kernel) c203tll_closed c203tlr_closed
theorem c203trll_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trll.values = true := by
  decide +kernel
theorem c203trlr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trlr.values = true := by
  decide +kernel
theorem c203trl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736779283022) c203trll c203trlr (by decide +kernel) c203trll_closed c203trlr_closed
theorem c203trrl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trrl.values = true := by
  decide +kernel
theorem c203trrr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trrr.values = true := by
  decide +kernel
theorem c203trr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737450371539) c203trrl c203trrr (by decide +kernel) c203trrl_closed c203trrr_closed
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737497164366) c203trl c203trr (by decide +kernel) c203trl_closed c203trr_closed
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24240404014) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 8782077207
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3008cce03cc3f10000c0000c403d
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 21582077207
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33f3c08cce03cc03d0cf40310000cc00fc4c02
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 1124477327
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03d3008cfef030031000000c30303f1
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1124477527
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcfcf0cfc00003c0f0f3cfc
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfc233f8ffe3008f020fc403d0cf4cc2
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1124477567
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0233f83f10003c3c00c403d
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part055
