import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def c128M : Machine 4 := unpackMachine4 115639227
noncomputable def c128tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0c3003c0cf0330000030000c000c0
noncomputable def c128tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43cccf300ccc03030ccc330cc
noncomputable def c128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c128tll c128tlr
noncomputable def c128trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf703d0cf4f3130c4331ccc403d
noncomputable def c128trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cf03330f0fec308cc203f8c03
noncomputable def c128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c128trl c128trr
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128tll_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tll.values = true := by
  decide +kernel
theorem c128tlr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tlr.values = true := by
  decide +kernel
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c128tll c128tlr (by decide +kernel) c128tll_closed c128tlr_closed
theorem c128trl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trl.values = true := by
  decide +kernel
theorem c128trr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trr.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c128trl c128trr (by decide +kernel) c128trl_closed c128trr_closed
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 115639247
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc733c030330ccccc0f00c3c000000c00000f0033c0
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003d0fcc73f31000f70f310c0c7303103cc4cf31
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc20330b0cc23330b00c2c3cf4cf3d00308c0c2
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3333f830030cf0c0cfe003fb00fe303fb0cfe
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0x330ccc00), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 115639267
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc0009a540035e326953350f53d5400000002281000178c8a04cd40057a443350f55e9100000af191800000000400cd400001000000abc6460cd4004f550
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19a2bc512c066aaf144b6a2827a9f79a8a29ea7de019a000102c00300578b6000cf55e2d80000045302019a27aae84066a9eaba100011914c09a8a00027de
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27514645409) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf55c02bde3255e22bc5ea7804f53d427a80010000), (unpackWindows 4 3 5 0x19a66a00030000), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27514645409) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 115639327
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3333cccf0300ccc30f00c300c000003000cc003c0
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0c0fe300cf0300f433d30c43313cc40c2
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 115639347
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc00c700ccc330ccc3003c00003000cc033c0
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc30cf40c20cc4f3100f40fe
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 115639387
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc00c700ccc330ccc3003c00003000cc033c0
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc30cf40c20cc4f3100f40fe
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 115639427
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f03fc00f00cc0f3033c0fc033003c00c000003000f0030c0
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc70313ff03fccff3ffc33f3f3cc3f333c30f3c3c3cf3cfc
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf40c2ccf7c3d0cf4f3dc0f7f3100f7331f0c43313cc4c3d
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc3330cf03fc0fcc3300ccfef3f80fe330bcc2c3fbc03
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 115639467
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c3003f83003033080f3d0030b303e03cc400310c0c403c000000c000303f0003d
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 115639527
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f33fc3f0303cccf0cc00f033000003000c3033c0
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0c0fe300cf0300f433d30c43313cc40c2
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 115639547
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c31ccf30fccff03c0cf033000003000c30303c
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc30ff8c033c0c33d0308ff13cc4cf100f40fe
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 115639587
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc00c703cccf30fcc3003c00003000cc033c0
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc30cf40c20cc4f3100f40fe
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 2678839207
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd03f403dc0f70fdcfc4c310fc40310003000c0c4ff1
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303cfc203f83c2c308cc2cf0b0fe
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 3958839207
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fdc0f4ff100f40fd0fc4c3133c40310003000c0c73f1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccfcffb0fe0ff8c03c0fb3c23f08cc2030b0c20f080fe
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 5238839207
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0fc73f13fc7031000300000c4c31
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b0c2330b3fd03f70fd0ff40c2
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c141tll c141tlr
noncomputable def c141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c3fe3f080fec3fb3fe
noncomputable def c141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c141trl c141trr
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141trl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141trl.values = true := by
  decide +kernel
theorem c141trr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141trr.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c141trl c141trr (by decide +kernel) c141trl_closed c141trr_closed
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 10358839207
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c4ccc0000c4c30000000c00033000c0c0
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f40c3d003f403f10ccc400f1033c4003d
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c142tll c142tlr
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33c330f0c33c300f0f00c33030f03c0cfe00cf800fe000f800c200f080fc2030f83003
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 11638839207
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333100fc40c31000c430310f0c4c30030300cc0000000c00000c00ccc0
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33c33030300c3c0300c3c00fe033f800c2030f403fd03f083003
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 15478839207
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfdf0f40fd0ff7c310fc4031000300030c403d
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc03f00ccfe0f080fef3f8c3f
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 16758839207
noncomputable def c145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f43f1cfc4ff1c0c4c31000300000c7c31
noncomputable def c145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308ffdfff7c02f3f43fd03f70fd33f73fd
noncomputable def c145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c145tll c145tlr
noncomputable def c145trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fbc3e03fb0fecf08fc2330bcc20f0bfc2
noncomputable def c145trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff300cc3fcff8ffefffbc3f
noncomputable def c145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c145trl c145trr
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tll_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tll.values = true := by
  decide +kernel
theorem c145tlr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tlr.values = true := by
  decide +kernel
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c145tll c145tlr (by decide +kernel) c145tll_closed c145tlr_closed
theorem c145trl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trl.values = true := by
  decide +kernel
theorem c145trr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trr.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c145trl c145trr (by decide +kernel) c145trl_closed c145trr_closed
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 18038839207
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff40c203f43fd3ff7c310fc4031000300030c403d
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff300fc0303f8cfef3f8c3f
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 21878839207
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff03f80c20f08c0303f43f100f4031000300030c43fd
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 23158839207
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe0f080fe300c3fd00f40fd30c4000c0000310fc40c2
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1402039207
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0c20f080fe30c403d000300000c40fd
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 2682039207
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f7031000300000c4c31
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe300f3c2c308cc20f08fc2
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 3962039207
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b03d03f70fdc0c4c31000300000c403d
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe300f3c2c308cc20f08fc2
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 5242039207
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b03d03f70fdc0c4c31000300000c403d
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3fb003300cfc233083c2cf080fe
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 9082039207
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0c20f080fe30c403d000300000c40fd
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 10362039207
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f0f0803e03f803d03f4031000300030c40c2
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 11642039207
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c0030f080fe300c03d03f4031000300030c40c2
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 15482039207
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc20f083fd03f7cfdfff7c3100f4031000300030c7c3d
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffffe300c3fe33fbcfe3ffbc03
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 16762039207
noncomputable def c157tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7c3100f7031000300000c4c31
noncomputable def c157tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30b0c2330bc02c3f43fdcff40c2
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c157tll c157tlr
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33ffffecff8ffe300fcfec3f8cfef0fb3c23f0bfc203f83fe
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tll.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlr.values = true := by
  decide +kernel
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 18042039207
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe0ff40c20f0bc3100f4031000300030c40fd
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff300fc030ff8ffefff8c3f
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 21882039207
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc0c20f080fe30c403d000300000c40fd
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 23162039207
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc0c20f080fe30c403d000300000c40fd
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 125239227
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc030f0c03d03080fe033003100030000030c31
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 125239247
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0c203f8c0300c4c310003000033003d
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 125239267
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303f80c200f8c0300f403130c400c00030000330002
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 125239327
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc700ccc300cc0c03300000300030030c0
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330c0c23cc403d0cf40fe
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 125239347
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cc300cc00c70c00003000cc0300c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330c0c23cc403d0cf40fe
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 125239387
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c730c033003103030c00003000cc0300c
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3033c0ccc303080fe3cc403d0cf4c03
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 125239527
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fc0ff333c3f0303c03f0cc00f033000003000c3033c0
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0cf0303f8c03330c03d0cf433100c4c313cc40c2
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 125239587
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0c203f8c0300c4c31000300003f003d
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 403639447
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff130c4f3133c433c000030000f0031
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cf03330c3ce0cf40c20338c03
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 406839447
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff10cc4f3133c4031000003c0cf0c31
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cf03330c3ce0cf40c20338c03
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 413239447
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cc4cf13fc4031000003c0cf0c31
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cf03330cc0303080ce0f38303
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 435639447
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c43313cc433c00003c000f0031
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330c0fe00f433d03083fe
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 445239447
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff130c4f3133c433c000030000f0031
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33c0ccc30f0c3fe0cf40c203f8c03
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 384439527
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc30cf40c2300c0310cc403c00000c00cf003d
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 4224439547
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f700fd303c4003dc00f70031003c7003c00000003c000c700f1
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f300f0cf0b33c20c00c03c2c0f0b00c23000800c230308c3c2
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 5504439547
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f03083c2c00c0f100f403c0000c0000c40fd
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 14464439547
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3f0f080fd0308c0300f403103c403c0003c0030f0c3d
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 18304439547
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f03083c2300c0f100f4c3c000003c00c40fd
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 384439587
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc30308c033c0c03100f403c00003000cf033d
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 563639207
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc300f833e300c03d0cf403100000c00cc40c2
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 14646839207
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3f30f83c200f8c0303f403d30f40310003c0003c40c2
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 15955639207
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d33c4ff100f4c31000030000c4f31
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc300fcf0303383ce300ccc3
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 15987639207
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cc4cf13fc4c3100003c000c4331
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc300fcc0303080fe0ff8f03
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 21056439207
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f300cf03330c03d0cf403100000c00cc40c2
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 771639527
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33df0c403df0f703c0000cc0f300031
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfccefcf40c23338c33
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 21261239207
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00f7c3d0cf40310000cc0f303c31
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3ccc330308ccef33bc33
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 787639227
noncomputable def c187tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4a05a36961eb8368da5801a00016961eb80005a587ae05a369616f5d1b683c93d746da0f16f580b683c0000000040000300b683c93d602da0f000951b683c
noncomputable def c187tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16f5d1b47b593d746d1ed56f580b47b593d602d1ed400900b47b55bd60001e564f580007955bd20000a04cf5800028100000008a040030002795
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79514098264) c187tll c187tlr
noncomputable def c187trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x678005b2e7ade5a36cb8000004530200005a36469eb78005b265bd746d1b064f5d1b46c1000c02d1b056f580b46c193d602d1b0400951b46c1
noncomputable def c187trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1eb7b68d5d3049eda3574c12780055d37ade5a3574c127968d5d37ade000120c067800058b7adeda36cb8127b68db2e0000da36529eb780055d3
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79346326318) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2501593013) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x146d005a368d2d1a00140010000), (unpackWindows 8 3 5 0x24093deb780cf93d6b7ac0030000), c187t⟩
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tll.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlr.values = true := by
  decide +kernel
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79514098264) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trl.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trr.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79346326318) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2501593013) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 787639267
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c2333bc31000030c00c403d
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 787639287
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f7031f0c403d3c33f0c000030ccc30031
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc33f0cc0f3f308cce030b0c2330bcce
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 787639327
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c4f3f13ccc4ff313c3c400313c0c4030c000000c0003c30fc31
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc3fce0c0cc3c330c3383cce000f40c3d0030833ce
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 787639347
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c4f3f13ccc4ff313c3c4f031030c40f0c00000030c000c4fc31
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc3fce0c0cc3c330c3383cce000f40c3d0030833ce
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 787639367
noncomputable def c192tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25685a0f24fad9b683cabeb66da0f2afa80b683c0000000040000300b683c93ea02da0f000959b683c
noncomputable def c192tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2402d9ed6afa8000795000c0009e540000002281abeb685a0f2af4800028133d60000a064fa8000795
noncomputable def c192tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2541238708284) c192tlll c192tllr
noncomputable def c192tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2402d9b064fada167b5abeb6859ed6afad9b67b5abea02d9ed400959b67b593eb66d9ed40095a167b5
noncomputable def c192tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x114c0a4fada166c1abeb6859b06afad9b66c1abea02d9b0400959b66c193eb66d9b040095a166c1
noncomputable def c192tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2541144991425) c192tlrl c192tlrr
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2541144991669) c192tll c192tlr
noncomputable def c192trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x49e5b36d5800036d094a00010b4252800036cd94a7d5e0016c980678005b2e00005b3652800042cd94a
noncomputable def c192trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d5edb42d59f5796d0b56049edb42d59f57c2cdb56049edb36d59f57b6cdb56049f0b36d5812796d0b56
noncomputable def c192trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153815792470) c192trll c192trlr
noncomputable def c192trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x49edb36b6c12796cdadb7d5e5b36b6c1278005adb7d5f0b42d59f578000483019e000162df578005adb
noncomputable def c192trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d5f0b42b6df57b6d0adb049f0b42b6df5796d0adb049f0b36b6df57c2cdadb049e5b42b6c127b6d0adb
noncomputable def c192trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153849346779) c192trrl c192trrr
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79392738134) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23922970) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb42d66d805b42d06da05b42166b6cd2d9a00140010000), (unpackWindows 8 3 5 0xabeb27d40093eaf049e033c0030000), c192t⟩
theorem c192tlll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlll.values = true := by
  decide +kernel
theorem c192tllr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tllr.values = true := by
  decide +kernel
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2541238708284) c192tlll c192tllr (by decide +kernel) c192tlll_closed c192tllr_closed
theorem c192tlrl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlrl.values = true := by
  decide +kernel
theorem c192tlrr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlrr.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2541144991425) c192tlrl c192tlrr (by decide +kernel) c192tlrl_closed c192tlrr_closed
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2541144991669) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trll.values = true := by
  decide +kernel
theorem c192trlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trlr.values = true := by
  decide +kernel
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153815792470) c192trll c192trlr (by decide +kernel) c192trll_closed c192trlr_closed
theorem c192trrl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trrl.values = true := by
  decide +kernel
theorem c192trrr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trrr.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153849346779) c192trrl c192trrr (by decide +kernel) c192trrl_closed c192trrr_closed
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79392738134) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23922970) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 787639387
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c4fcf10fcc433313ccc4ff31030c400313c0c4030c00000030003c30fc31
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc3f33030cc3fce0c0cc3c330f33830ce033380c3d3ffc4003d0030833ce
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 787639427
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031f0c403d0cf0f3c0000cc0f303f3c
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cccce3cf7f3d030bcce
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 787639447
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f13cfc430f13f0c4ff310f3c400313c0c4033c000000f0003cf00c31
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc3f3303f383fce0c0cc30ce0f3380c3d3ffc4003d0030803ce
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 787639467
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce30cf0c2c0f40c2330b031f0c733c000033c00c403d
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 787639487
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f3380c23338c3300f4031f0c4f3c000033cfcf3c3d
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 787639567
noncomputable def c198tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf58000281936a02da2f2ada80b68bcabd20000a06adada368b4000000004000095a368b4936b68da2d000300b68bc
noncomputable def c198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x936b68d9b16ada80b66c5002568d9b1400900b66c5936a0001e56ada8000795000c0009e564da80b66c5
noncomputable def c198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c198tll c198tlr
noncomputable def c198trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x49b1b46d5812696d1b566d5a5b46d580678005b2e00000114c0800016d191a6d5e0016c9800046d194a
noncomputable def c198trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d5b1b46b6db5696d1adb049b1b46b6db568005adb6d5e000120c067800058b049a0016b6c12696d1adb
noncomputable def c198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878719798102) c198trl c198trr
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944965764805) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x168d805b46d12da200140010000), (unpackWindows 9 3 5 0x55b5936a0049b5780cf6d5a09340030000), c198t⟩
theorem c198tll_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tll.values = true := by
  decide +kernel
theorem c198tlr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tlr.values = true := by
  decide +kernel
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c198tll c198tlr (by decide +kernel) c198tll_closed c198tlr_closed
theorem c198trl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198trl.values = true := by
  decide +kernel
theorem c198trr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198trr.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878719798102) c198trl c198trr (by decide +kernel) c198trl_closed c198trr_closed
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944965764805) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 790839207
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f3380c23338c333cf7c3d0cf7c31000003100f7f3d
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 794039207
noncomputable def c200tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2002da6e6ada8000695000c0009a54000000228100000000402ad4800028133560000a060da8000695
noncomputable def c200tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2002d9b360dada769b9ab6b69da6e6adad9d69b9ab6a02da6e400859d69b9836b675a6e40085a769b9
noncomputable def c200tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257677150649) c200tlll c200tllr
noncomputable def c200tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x114c0a0dada766cdab6b69d9b36adad9d66cdab6a02d9b3400859d66cd836b6759b340085a766cd
noncomputable def c200tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab6b6759cd800859d6736836b6759cda0da80b67366d5a0016c980668005b2e000c02d9cdaada80b6736
noncomputable def c200tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23914522) c200tlrl c200tlrr
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257677149901) c200tll c200tlr
noncomputable def c200trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x41a5b3ad580003ad384200013b4e1080004ece842836b69d9cdaadada767360000eb3a10800016d3842
noncomputable def c200trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d5aeb4ed59b5696d3b56041aeb4ed59b56ceceb56041aeb3ad59b56baceb56041b3b3ad5810696d3b56
noncomputable def c200trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878669454166) c200trll c200trlr
noncomputable def c200trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x41aeb3ab6c10696ceadb6d5a5b3ab6c1068005adb6d5b3b4ed59b568000483019a000162db568005adb
noncomputable def c200trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d5b3b4eb6db56bad3adb041b3b4eb6db5696d3adb041b3b3ab6db56ceceadb041a5b4eb6c106bad3adb
noncomputable def c200trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878707202779) c200trrl c200trrr
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70546963286) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2242340662) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4ed675805b4ed375a65b4e7673ace2d9c00140010000), (unpackWindows 8 3 5 0xab6b06d400836ad041a03340030000), c200t⟩
theorem c200tlll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlll.values = true := by
  decide +kernel
theorem c200tllr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tllr.values = true := by
  decide +kernel
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257677150649) c200tlll c200tllr (by decide +kernel) c200tlll_closed c200tllr_closed
theorem c200tlrl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlrl.values = true := by
  decide +kernel
theorem c200tlrr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlrr.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23914522) c200tlrl c200tlrr (by decide +kernel) c200tlrl_closed c200tlrr_closed
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257677149901) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trll.values = true := by
  decide +kernel
theorem c200trlr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trlr.values = true := by
  decide +kernel
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878669454166) c200trll c200trlr (by decide +kernel) c200trll_closed c200trlr_closed
theorem c200trrl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trrl.values = true := by
  decide +kernel
theorem c200trrr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trrr.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878707202779) c200trrl c200trrr (by decide +kernel) c200trrl_closed c200trrr_closed
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70546963286) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2242340662) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 2077239207
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03100cc7ccc0000c4f031f03000cc00000000c030300ccc0
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33d3ccf4003d3c0f7f03d0f3c433f13ccc7f3310c3c43ff1
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c201tll c201tlr
noncomputable def c201trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ce03f383cce3f33bfcce3c33bf0ce003080cc20c3380cce
noncomputable def c201trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3ffcf300c3c330f0c3cff0f3fc0cc033303ccc3cf3
noncomputable def c201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c201trl c201trr
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201trl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trl.values = true := by
  decide +kernel
theorem c201trr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trr.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c201trl c201trr (by decide +kernel) c201trl_closed c201trr_closed
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 8477239207
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc4003d3c3c4fcf13cfc4fc313ccc40031000000c003c0c4ff31
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c3c330cccc3f330cf383fce0030830ce0f3383033
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 14877239207
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d00c7c310000cc0f30003d
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff3cc33f3cffc33333bcce30cccf3
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 819639227
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03d0308cfe0f30031000000c0333c31
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 819639327
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc40c313f0c4ff3103f300031000000f0000f30f031
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f330fff830330f0cc30fe000f40c3d003083cfe
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 819639427
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc0003c00f0f3cfc
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfe30cc0c200f4c3df0f4cfe
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 819639467
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c233fbc3100003fc00c403d
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 8509239207
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf4ff313cfc4fff13c0c40c31000000f00000c4fc31
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0f0cc3f3300f3c3ffe0030830fe0f3f83033
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1053239267
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433100f43cc00000c00330031
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3333ccc033003830e0338c33
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1075639267
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c433100f40cc00000c00f003cc
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc3fe00f833e03f8c33
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1085239267
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20cc403d0cf43cc00003c00330031
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fccc330cf80fe0ff8f33
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 6144439287
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc200cc33100f433d03303cc00000c00f00031
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf33cc3f30cccf3303ccff3
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1024439327
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30308c333ccc03100f40cc00003000f3033d
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1024439347
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30308c333ccc33100f43cc00000cc00c433d
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 3584439367
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f100f703d00c703100000ccc3300f1
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f3c23f08c33c308cc2cc08f0203083c2
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 4864439367
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f100f703d00c703100000ccc3300f1
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c3c2cf08fc2030b0c20c0b3023c08cc2
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 17664439367
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020c080fd00f703dc3f703103c70cc00000cc00c70f1
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3fcf08fc2ff08cc2f3080c23c0bf02c3083c2
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 1024439387
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc0c230ccf3300f40310cc40cc00000c00f3033d
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1024439527
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc330cf40c23ccc0310cc40fc00003c00ff003d
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 15104439547
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd30f43f100f7c3dfff0cfcf3f3c3c0003c0003f0031
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fc3c230cfffd0ff4ffd030bc33
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 16384439547
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4003d3c0f7f03dfc3f000310000000fc3c3f003f1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0cc30ff3c3fc0fc23cff7f3fd003083033
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 18944439547
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff403d03f43fdf3f003100000fc33f03f1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f03083c230cfc3f
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 3584439567
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f403100000fcc3f3031
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc230cc3c2030b0c2330b3c2
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 4864439567
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f403100000fcc3f3031
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc230cc3c2030b0c2330b3c2
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 17664439567
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b03d03f70fd00c703100000fcc3f003d
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3f0bfc230cc3c2c308cc2f30b3c2
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 1024439587
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff33ccc0c230cccf300f40310cc40fc00003c00ff033d
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 2387639207
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c43331000c43031030c4c30030300cc0000000c00000c00ccc0
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c330f0f0cc33330c03c00ce033380cfd030f400fd003083033
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 2394039207
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c3c20c080c203380f100f4031000300030c40fd
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 2397239207
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d0c0c43331033c4ccc000000c000303000031
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f0c0cc03330c03c00ce033f400c200f080cce
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 2426039207
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c0c20f080fe30c403d000300000c40fd
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 6227639207
noncomputable def c231tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc4cf103c70f10fc4031c0c730000003003c00c31
noncomputable def c231tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f08cc2030b0c20f0b0fd0ff733dc0f433d03f73fd
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c231tll c231tlr
noncomputable def c231trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30fcc0f3ccccf33c3cf03330cf3cec3383ce00cc333
noncomputable def c231trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c30fcc3f00f3fcc00f303cf0f
noncomputable def c231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c231trl c231trr
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c231t⟩
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tll.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tlr.values = true := by
  decide +kernel
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231trl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231trl.values = true := by
  decide +kernel
theorem c231trr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231trr.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c231trl c231trr (by decide +kernel) c231trl_closed c231trr_closed
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 6259639207
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f1c3c4f3103c4cf10cc4031c0c73c000003c03f03331
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0b0c2cff40c233080fdc3f433d00f703dccf43fd
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c232tll c232tlr
noncomputable def c232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f303cf3333ccf0f330cc033c0cc3fe03fb0fecff8333
noncomputable def c232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c30fcc3f00f3fcc00f303cf0f
noncomputable def c232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c232trl c232trr
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232trl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232trl.values = true := by
  decide +kernel
theorem c232trr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232trr.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c232trl c232trr (by decide +kernel) c232trl_closed c232trr_closed
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1155639527
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f03fc00c403c00000c00f0033c
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc3ce0cf40c20338c33
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 21645239207
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce00f433d030803100000c00f00331
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fcff330ccf3333cc03f
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 1171639207
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30f38c333ccc33d0308031000030000f40ce
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 1174839207
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30f38c333ccc33d0308331000003100f40ce
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 2458039207
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c3c20c080c203380f100f4031000300030c40fd
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 1181239207
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff330cc3333ccc0c2033803d00000310cf43ce
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1187639527
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3133f03fc3ff0f3c00003c030f00fc
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333cc0fe00f433d03083fe
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 1203639207
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc3303f83fe3ccc03d0cf403100003c00cc40c2
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 2490039207
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c0c20f080fe30c403d000300000c40fd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 2496439527
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f03fc00c403c00000c00f0033c
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf330cf40c230cccf3
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 5107639207
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e00f433d030803100000c00f00331
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3303f83fe30cccf3
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 8896439207
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf3ccccf33fcc33d0308031000030000f4c33
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 15296439527
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3133f03fc3ff0f3c00003c030f00fc
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff303fcc3300f433d0308f33
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 21696439207
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccf330ccf333fcc03d0cf403100003c00cc40c2
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 83679447
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc303383ce0cf4ff100f40c23cc403130c403c00003000cf0cf1
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 86879447
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc303383ce0cf4ff100f40c23cc4c310cc433c000003c00c4cf1
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 93279447
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc403c00000c00f0033c
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c3ce0c0c0c23fc403d0cf40ce
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 115679447
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0fe0ff833d3fc403d0308f3130c43310cf00000f0003c00c4cf1
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 83679487
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c4f3100c433cccf303100f0f00c3003000003000cc0303c
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cf03c338c03030f0c2330b33dc0f433d03080ce
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 86879487
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c43310cf003cc0f33000003000c30333c
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cf03c338c03030f0c2330b33dc0f433d03080ce
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 93279487
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf310cc7331c0c733c00c4c31c0f30c000f33000003000030033c
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3cc0cc030c0cf03033b0c2330b33dc0f433d030b0ce
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 723679227
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf303080ce00f4c313cc433d3c330c030303000003000cc00031
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 726879227
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf303080ce00f43313cc433d00c4c0c3c333000003000c300c31
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 733279227
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0ce0ccc33d3cc403d03080313030f0cc300000c0033003300c31
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 755679227
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c030330c00003000cc003c0
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0c203f803d30c43313cc433d
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part069
