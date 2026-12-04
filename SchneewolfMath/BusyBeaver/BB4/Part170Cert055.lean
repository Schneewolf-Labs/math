import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3938M : Machine 4 := unpackMachine4 10191365577
noncomputable def c3938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c83f13cc40f1f0c8ffc30c4cfc00c03f00ff0331
noncomputable def c3938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf33cf00fc33c3ce3f38c0e3fcbff2333b033
noncomputable def c3938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3938tl c3938tr
noncomputable def c3938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3938t⟩
theorem c3938tl_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tl.values = true := by
  decide +kernel
theorem c3938tr_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tr.values = true := by
  decide +kernel
theorem c3938t_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3938tl c3938tr (by decide +kernel) c3938tl_closed c3938tr_closed
noncomputable def c3938 : VerifiedNonhalting4 := ⟨c3938M,
  GhostNGram.check_neverHalts c3938M c3938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3938t_closed)⟩
noncomputable def c3939M : Machine 4 := unpackMachine4 10191365597
noncomputable def c3939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3cc0ec0cccf303c4cf200c03fc0cc4ff2
noncomputable def c3939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3939t⟩
theorem c3939t_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939t.values = true := by
  decide +kernel
noncomputable def c3939 : VerifiedNonhalting4 := ⟨c3939M,
  GhostNGram.check_neverHalts c3939M c3939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3939t_closed)⟩
noncomputable def c3940M : Machine 4 := unpackMachine4 10191573217
noncomputable def c3940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3c0cf33333ccc0e33c8ff203c40300cc03310f34f0e
noncomputable def c3940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3940t⟩
theorem c3940t_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940t.values = true := by
  decide +kernel
noncomputable def c3940 : VerifiedNonhalting4 := ⟨c3940M,
  GhostNGram.check_neverHalts c3940M c3940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3940t_closed)⟩
noncomputable def c3941M : Machine 4 := unpackMachine4 10191685217
noncomputable def c3941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3cec0cccf333c8ff200c033103c4c0e
noncomputable def c3941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3941t⟩
theorem c3941t_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941t.values = true := by
  decide +kernel
noncomputable def c3941 : VerifiedNonhalting4 := ⟨c3941M,
  GhostNGram.check_neverHalts c3941M c3941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3941t_closed)⟩
noncomputable def c3942M : Machine 4 := unpackMachine4 10191845217
noncomputable def c3942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303b03333cccf200c033103c4ff2
noncomputable def c3942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3942t⟩
theorem c3942t_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942t.values = true := by
  decide +kernel
noncomputable def c3942 : VerifiedNonhalting4 := ⟨c3942M,
  GhostNGram.check_neverHalts c3942M c3942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3942t_closed)⟩
noncomputable def c3943M : Machine 4 := unpackMachine4 11469125217
noncomputable def c3943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302cfc4c020c0b0f100c303103c43f1
noncomputable def c3943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f0cf0f3f0333038cce3f38cf3
noncomputable def c3943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c3943tl c3943tr
noncomputable def c3943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3943t⟩
theorem c3943tl_closed : every (GhostNGram.checkLocal c3943M c3943S 1) c3943tl.values = true := by
  decide +kernel
theorem c3943tr_closed : every (GhostNGram.checkLocal c3943M c3943S 1) c3943tr.values = true := by
  decide +kernel
theorem c3943t_closed : every (GhostNGram.checkLocal c3943M c3943S 1) c3943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c3943tl c3943tr (by decide +kernel) c3943tl_closed c3943tr_closed
noncomputable def c3943 : VerifiedNonhalting4 := ⟨c3943M,
  GhostNGram.check_neverHalts c3943M c3943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3943t_closed)⟩
noncomputable def c3944M : Machine 4 := unpackMachine4 11469765217
noncomputable def c3944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3cfc3cccf3cfccf0ec0cc30200c00f1303b333
noncomputable def c3944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3944t⟩
theorem c3944t_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944t.values = true := by
  decide +kernel
noncomputable def c3944 : VerifiedNonhalting4 := ⟨c3944M,
  GhostNGram.check_neverHalts c3944M c3944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3944t_closed)⟩
noncomputable def c3945M : Machine 4 := unpackMachine4 11469973217
noncomputable def c3945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3c0cf33333ccc0e0c08f02003403000c40f13008f0e
noncomputable def c3945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3945t⟩
theorem c3945t_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945t.values = true := by
  decide +kernel
noncomputable def c3945 : VerifiedNonhalting4 := ⟨c3945M,
  GhostNGram.check_neverHalts c3945M c3945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3945t_closed)⟩
noncomputable def c3946M : Machine 4 := unpackMachine4 11470053217
noncomputable def c3946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce0c08f0230383f100f403100c00f003c4c02
noncomputable def c3946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c3946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3946tl c3946tr
noncomputable def c3946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3946t⟩
theorem c3946tl_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946tl.values = true := by
  decide +kernel
theorem c3946tr_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946tr.values = true := by
  decide +kernel
theorem c3946t_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3946tl c3946tr (by decide +kernel) c3946tl_closed c3946tr_closed
noncomputable def c3946 : VerifiedNonhalting4 := ⟨c3946M,
  GhostNGram.check_neverHalts c3946M c3946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3946t_closed)⟩
noncomputable def c3947M : Machine 4 := unpackMachine4 11470581217
noncomputable def c3947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc33400d03c70f1c034ff0ffc0cf000c3c30f3c0031
noncomputable def c3947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf303b03333cc332ccc8fcd0f373cd30c8f32
noncomputable def c3947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3947tl c3947tr
noncomputable def c3947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3947t⟩
theorem c3947tl_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947tl.values = true := by
  decide +kernel
theorem c3947tr_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947tr.values = true := by
  decide +kernel
theorem c3947t_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3947tl c3947tr (by decide +kernel) c3947tl_closed c3947tr_closed
noncomputable def c3947 : VerifiedNonhalting4 := ⟨c3947M,
  GhostNGram.check_neverHalts c3947M c3947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3947t_closed)⟩
noncomputable def c3948M : Machine 4 := unpackMachine4 11470613217
noncomputable def c3948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3c0cf33333ccc0e0f343323fc00300cc0cf003c4f0e
noncomputable def c3948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3948t⟩
theorem c3948t_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948t.values = true := by
  decide +kernel
noncomputable def c3948 : VerifiedNonhalting4 := ⟨c3948M,
  GhostNGram.check_neverHalts c3948M c3948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3948t_closed)⟩
noncomputable def c3949M : Machine 4 := unpackMachine4 11470661217
noncomputable def c3949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ef0c83323ff7cfd0ff7ffdf0f7c3103c4cf000c3c303fc0cfd
noncomputable def c3949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcfffcf3f33fcc3cff3cf0f333cf0333c3bf0e03cc3f3
noncomputable def c3949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3949tl c3949tr
noncomputable def c3949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3949t⟩
theorem c3949tl_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949tl.values = true := by
  decide +kernel
theorem c3949tr_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949tr.values = true := by
  decide +kernel
theorem c3949t_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3949tl c3949tr (by decide +kernel) c3949tl_closed c3949tr_closed
noncomputable def c3949 : VerifiedNonhalting4 := ⟨c3949M,
  GhostNGram.check_neverHalts c3949M c3949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3949t_closed)⟩
noncomputable def c3950M : Machine 4 := unpackMachine4 11470725217
noncomputable def c3950tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ff1ffc4cf100c3c3103c7cf1
noncomputable def c3950tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c38c0e0cc8f32fccbc0e
noncomputable def c3950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3950tll c3950tlr
noncomputable def c3950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cfffcf00f0f3f3f3f3cc3f3c3cffcec0cc0f333ccff3
noncomputable def c3950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c3950tl c3950tr
noncomputable def c3950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3950t⟩
theorem c3950tll_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tll.values = true := by
  decide +kernel
theorem c3950tlr_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tlr.values = true := by
  decide +kernel
theorem c3950tl_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3950tll c3950tlr (by decide +kernel) c3950tll_closed c3950tlr_closed
theorem c3950tr_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tr.values = true := by
  decide +kernel
theorem c3950t_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c3950tl c3950tr (by decide +kernel) c3950tl_closed c3950tr_closed
noncomputable def c3950 : VerifiedNonhalting4 := ⟨c3950M,
  GhostNGram.check_neverHalts c3950M c3950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3950t_closed)⟩
noncomputable def c3951M : Machine 4 := unpackMachine4 11471365237
noncomputable def c3951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf323038c3203c43f10cc800c0c300f000c03300fc00cc
noncomputable def c3951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f30f3fcf00fc33f0f333cf0333338fcecccf3f3
noncomputable def c3951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3951tl c3951tr
noncomputable def c3951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3951t⟩
theorem c3951tl_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951tl.values = true := by
  decide +kernel
theorem c3951tr_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951tr.values = true := by
  decide +kernel
theorem c3951t_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3951tl c3951tr (by decide +kernel) c3951tl_closed c3951tr_closed
noncomputable def c3951 : VerifiedNonhalting4 := ⟨c3951M,
  GhostNGram.check_neverHalts c3951M c3951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3951t_closed)⟩
noncomputable def c3952M : Machine 4 := unpackMachine4 11471365277
noncomputable def c3952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3338fce0c3800e3038f0e0cc83f130c80cc00c00f003c4f32
noncomputable def c3952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cfcc3cff3c03f0cf0fcf0f333cf333c0cc33303cf3f3
noncomputable def c3952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3952tl c3952tr
noncomputable def c3952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3952t⟩
theorem c3952tl_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952tl.values = true := by
  decide +kernel
theorem c3952tr_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952tr.values = true := by
  decide +kernel
theorem c3952t_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3952tl c3952tr (by decide +kernel) c3952tl_closed c3952tr_closed
noncomputable def c3952 : VerifiedNonhalting4 := ⟨c3952M,
  GhostNGram.check_neverHalts c3952M c3952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3952t_closed)⟩
noncomputable def c3953M : Machine 4 := unpackMachine4 11471365297
noncomputable def c3953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce3f38c0e0cc8f323c383f100c80cc00c00f003c4c32
noncomputable def c3953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0c3f30fc33cff3003ccf3cccf0f3cfcf00f
noncomputable def c3953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3953tl c3953tr
noncomputable def c3953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3953t⟩
theorem c3953tl_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tl.values = true := by
  decide +kernel
theorem c3953tr_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tr.values = true := by
  decide +kernel
theorem c3953t_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3953tl c3953tr (by decide +kernel) c3953tl_closed c3953tr_closed
noncomputable def c3953 : VerifiedNonhalting4 := ⟨c3953M,
  GhostNGram.check_neverHalts c3953M c3953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3953t_closed)⟩
noncomputable def c3954M : Machine 4 := unpackMachine4 11471365337
noncomputable def c3954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce0cc8f3230380f10fc40f000c03300330c32
noncomputable def c3954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c3954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3954tl c3954tr
noncomputable def c3954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3954t⟩
theorem c3954tl_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tl.values = true := by
  decide +kernel
theorem c3954tr_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tr.values = true := by
  decide +kernel
theorem c3954t_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3954tl c3954tr (by decide +kernel) c3954tl_closed c3954tr_closed
noncomputable def c3954 : VerifiedNonhalting4 := ⟨c3954M,
  GhostNGram.check_neverHalts c3954M c3954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3954t_closed)⟩
noncomputable def c3955M : Machine 4 := unpackMachine4 11471365357
noncomputable def c3955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff23038f3230c833233c833103c40cc00c00f00f303f1
noncomputable def c3955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f30f3fcf00fc33f0f333cf0333338fcecccf3f3
noncomputable def c3955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3955tl c3955tr
noncomputable def c3955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3955t⟩
theorem c3955tl_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955tl.values = true := by
  decide +kernel
theorem c3955tr_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955tr.values = true := by
  decide +kernel
theorem c3955t_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3955tl c3955tr (by decide +kernel) c3955tl_closed c3955tr_closed
noncomputable def c3955 : VerifiedNonhalting4 := ⟨c3955M,
  GhostNGram.check_neverHalts c3955M c3955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3955t_closed)⟩
noncomputable def c3956M : Machine 4 := unpackMachine4 11471365377
noncomputable def c3956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383323cc8c0e03c43f100c00f00330c32
noncomputable def c3956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c3956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3956tl c3956tr
noncomputable def c3956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3956t⟩
theorem c3956tl_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tl.values = true := by
  decide +kernel
theorem c3956tr_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tr.values = true := by
  decide +kernel
theorem c3956t_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3956tl c3956tr (by decide +kernel) c3956tl_closed c3956tr_closed
noncomputable def c3956 : VerifiedNonhalting4 := ⟨c3956M,
  GhostNGram.check_neverHalts c3956M c3956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3956t_closed)⟩
noncomputable def c3957M : Machine 4 := unpackMachine4 11471365397
noncomputable def c3957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcec0ccf0e3cc8c0e33383f130c80cc00c00f003c4332
noncomputable def c3957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03f30fc33c3f3cfcf0f3cccc0f333ccff3
noncomputable def c3957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c3957tl c3957tr
noncomputable def c3957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3957t⟩
theorem c3957tl_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957tl.values = true := by
  decide +kernel
theorem c3957tr_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957tr.values = true := by
  decide +kernel
theorem c3957t_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c3957tl c3957tr (by decide +kernel) c3957tl_closed c3957tr_closed
noncomputable def c3957 : VerifiedNonhalting4 := ⟨c3957M,
  GhostNGram.check_neverHalts c3957M c3957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3957t_closed)⟩
noncomputable def c3958M : Machine 4 := unpackMachine4 11471365477
noncomputable def c3958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383323cc8c0e03c43f100c00f003f0c32
noncomputable def c3958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c3958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3958tl c3958tr
noncomputable def c3958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3958t⟩
theorem c3958tl_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tl.values = true := by
  decide +kernel
theorem c3958tr_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tr.values = true := by
  decide +kernel
theorem c3958t_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3958tl c3958tr (by decide +kernel) c3958tl_closed c3958tr_closed
noncomputable def c3958 : VerifiedNonhalting4 := ⟨c3958M,
  GhostNGram.check_neverHalts c3958M c3958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3958t_closed)⟩
noncomputable def c3959M : Machine 4 := unpackMachine4 11471365497
noncomputable def c3959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333f380333c3800e3038cce0cc83f130c80fc00c00f003c4f32
noncomputable def c3959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf3c3cc0fcc3f0cf3fcc3f3cfcf0f3cccc0f333cf00f
noncomputable def c3959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c3959tl c3959tr
noncomputable def c3959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3959t⟩
theorem c3959tl_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tl.values = true := by
  decide +kernel
theorem c3959tr_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tr.values = true := by
  decide +kernel
theorem c3959t_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c3959tl c3959tr (by decide +kernel) c3959tl_closed c3959tr_closed
noncomputable def c3959 : VerifiedNonhalting4 := ⟨c3959M,
  GhostNGram.check_neverHalts c3959M c3959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3959t_closed)⟩
noncomputable def c3960M : Machine 4 := unpackMachine4 11471365537
noncomputable def c3960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce0cc8f3230380f10fc43f000c00f003f0c32
noncomputable def c3960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c3960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3960tl c3960tr
noncomputable def c3960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3960t⟩
theorem c3960tl_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tl.values = true := by
  decide +kernel
theorem c3960tr_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tr.values = true := by
  decide +kernel
theorem c3960t_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3960tl c3960tr (by decide +kernel) c3960tl_closed c3960tr_closed
noncomputable def c3960 : VerifiedNonhalting4 := ⟨c3960M,
  GhostNGram.check_neverHalts c3960M c3960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3960t_closed)⟩
noncomputable def c3961M : Machine 4 := unpackMachine4 11471365557
noncomputable def c3961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383323cc8c0e03c43f100c00f003f0c32
noncomputable def c3961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c3961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3961tl c3961tr
noncomputable def c3961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3961t⟩
theorem c3961tl_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961tl.values = true := by
  decide +kernel
theorem c3961tr_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961tr.values = true := by
  decide +kernel
theorem c3961t_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3961tl c3961tr (by decide +kernel) c3961tl_closed c3961tr_closed
noncomputable def c3961 : VerifiedNonhalting4 := ⟨c3961M,
  GhostNGram.check_neverHalts c3961M c3961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3961t_closed)⟩
noncomputable def c3962M : Machine 4 := unpackMachine4 11471365577
noncomputable def c3962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0cc8f320fc80f10fc43f000c00f003f0c32
noncomputable def c3962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03f30fc33ccf3cfcf3333f3b033c3ccff3
noncomputable def c3962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3962tl c3962tr
noncomputable def c3962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3962t⟩
theorem c3962tl_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962tl.values = true := by
  decide +kernel
theorem c3962tr_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962tr.values = true := by
  decide +kernel
theorem c3962t_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3962tl c3962tr (by decide +kernel) c3962tl_closed c3962tr_closed
noncomputable def c3962 : VerifiedNonhalting4 := ⟨c3962M,
  GhostNGram.check_neverHalts c3962M c3962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3962t_closed)⟩
noncomputable def c3963M : Machine 4 := unpackMachine4 11471365597
noncomputable def c3963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce3cc8c0e3c383f130c80fc00c00f003c4332
noncomputable def c3963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf0fcf3f3cccf0f333ccff3
noncomputable def c3963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3963tl c3963tr
noncomputable def c3963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3963t⟩
theorem c3963tl_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963tl.values = true := by
  decide +kernel
theorem c3963tr_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963tr.values = true := by
  decide +kernel
theorem c3963t_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3963tl c3963tr (by decide +kernel) c3963tl_closed c3963tr_closed
noncomputable def c3963 : VerifiedNonhalting4 := ⟨c3963M,
  GhostNGram.check_neverHalts c3963M c3963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3963t_closed)⟩
noncomputable def c3964M : Machine 4 := unpackMachine4 11471525217
noncomputable def c3964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3cfc3cccf3cfccf0ec0cc33200c00f1303b333
noncomputable def c3964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3964t⟩
theorem c3964t_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964t.values = true := by
  decide +kernel
noncomputable def c3964 : VerifiedNonhalting4 := ⟨c3964M,
  GhostNGram.check_neverHalts c3964M c3964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3964t_closed)⟩
noncomputable def c3965M : Machine 4 := unpackMachine4 15308805237
noncomputable def c3965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ff03c70f100c300c3330c0e
noncomputable def c3965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3965t⟩
theorem c3965t_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965t.values = true := by
  decide +kernel
noncomputable def c3965 : VerifiedNonhalting4 := ⟨c3965M,
  GhostNGram.check_neverHalts c3965M c3965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3965t_closed)⟩
noncomputable def c3966M : Machine 4 := unpackMachine4 15308813257
noncomputable def c3966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc3c700d00c0ccc03c4c0e
noncomputable def c3966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3966t⟩
theorem c3966t_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966t.values = true := by
  decide +kernel
noncomputable def c3966 : VerifiedNonhalting4 := ⟨c3966M,
  GhostNGram.check_neverHalts c3966M c3966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3966t_closed)⟩
noncomputable def c3967M : Machine 4 := unpackMachine4 15308837257
noncomputable def c3967tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd0c038c00d0033700cd0cf3000f1000c030300c33300f1
noncomputable def c3967tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ffc03ffc0ffc0fff0cfcc003f300ccc0f30c3cf003f
noncomputable def c3967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c3967tl c3967tr
noncomputable def c3967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c3967t⟩
theorem c3967tl_closed : every (GhostNGram.checkLocal c3967M c3967S 2) c3967tl.values = true := by
  decide +kernel
theorem c3967tr_closed : every (GhostNGram.checkLocal c3967M c3967S 2) c3967tr.values = true := by
  decide +kernel
theorem c3967t_closed : every (GhostNGram.checkLocal c3967M c3967S 2) c3967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c3967tl c3967tr (by decide +kernel) c3967tl_closed c3967tr_closed
noncomputable def c3967 : VerifiedNonhalting4 := ⟨c3967M,
  GhostNGram.check_neverHalts c3967M c3967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3967t_closed)⟩
noncomputable def c3968M : Machine 4 := unpackMachine4 15308853257
noncomputable def c3968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c03730d3cc0ccc00c0c300cc0fcc
noncomputable def c3968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf3cfccff3c0cf333cf34c0e3c3b0f3
noncomputable def c3968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3968tl c3968tr
noncomputable def c3968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3968t⟩
theorem c3968tl_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tl.values = true := by
  decide +kernel
theorem c3968tr_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tr.values = true := by
  decide +kernel
theorem c3968t_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3968tl c3968tr (by decide +kernel) c3968tl_closed c3968tr_closed
noncomputable def c3968 : VerifiedNonhalting4 := ⟨c3968M,
  GhostNGram.check_neverHalts c3968M c3968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3968t_closed)⟩
noncomputable def c3969M : Machine 4 := unpackMachine4 15308933257
noncomputable def c3969tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aabd6cd0d0002cdbfba82aaa004d0d0aaacdb34342aaa004da80aaacdb36a0000000006000007eef1800001d6fc600aaaf5b36a0
noncomputable def c3969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb7f1400037e32810000dfdde5411d0000e9d00220075ba000000032812aab36fd170aaaf5bf45c0022001f5900005de3281
noncomputable def c3969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732963132468) c3969tll c3969tlr
noncomputable def c3969trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001439554026d9fd5550d9b67f555403ad9fd015409b7f54055366dfd5555009b6735554366d9cd55500eb673555400009f5
noncomputable def c3969trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5503adaff0154dfdeafc055026daff0154d9b6bfc00000f9897000b36fd438002f5bf50e01540000e0c0028007cab
noncomputable def c3969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804189454) c3969trl c3969trr
noncomputable def c3969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465657592269) c3969tl c3969tr
noncomputable def c3969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x75bf9b7e0075bfbf5b39b66004ff7783ad6cda09b40038000), (unpackWindows 5 3 5 0x1555002202a80028000), c3969t⟩
theorem c3969tll_closed : every (GhostNGram.checkLocal c3969M c3969S 2) c3969tll.values = true := by
  decide +kernel
theorem c3969tlr_closed : every (GhostNGram.checkLocal c3969M c3969S 2) c3969tlr.values = true := by
  decide +kernel
theorem c3969tl_closed : every (GhostNGram.checkLocal c3969M c3969S 2) c3969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732963132468) c3969tll c3969tlr (by decide +kernel) c3969tll_closed c3969tlr_closed
theorem c3969trl_closed : every (GhostNGram.checkLocal c3969M c3969S 2) c3969trl.values = true := by
  decide +kernel
theorem c3969trr_closed : every (GhostNGram.checkLocal c3969M c3969S 2) c3969trr.values = true := by
  decide +kernel
theorem c3969tr_closed : every (GhostNGram.checkLocal c3969M c3969S 2) c3969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804189454) c3969trl c3969trr (by decide +kernel) c3969trl_closed c3969trr_closed
theorem c3969t_closed : every (GhostNGram.checkLocal c3969M c3969S 2) c3969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465657592269) c3969tl c3969tr (by decide +kernel) c3969tl_closed c3969tr_closed
noncomputable def c3969 : VerifiedNonhalting4 := ⟨c3969M,
  GhostNGram.check_neverHalts c3969M c3969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3969t_closed)⟩
noncomputable def c3970M : Machine 4 := unpackMachine4 15308941257
noncomputable def c3970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfc0ec0cfcf3c0f4cf1f3c7ccc00c0ccc03c4c0e
noncomputable def c3970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3970t⟩
theorem c3970t_closed : every (GhostNGram.checkLocal c3970M c3970S 1) c3970t.values = true := by
  decide +kernel
noncomputable def c3970 : VerifiedNonhalting4 := ⟨c3970M,
  GhostNGram.check_neverHalts c3970M c3970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3970t_closed)⟩
noncomputable def c3971M : Machine 4 := unpackMachine4 15308957257
noncomputable def c3971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333cf03d00c0ccc03c4c0e
noncomputable def c3971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3971t⟩
theorem c3971t_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971t.values = true := by
  decide +kernel
noncomputable def c3971 : VerifiedNonhalting4 := ⟨c3971M,
  GhostNGram.check_neverHalts c3971M c3971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3971t_closed)⟩
noncomputable def c3972M : Machine 4 := unpackMachine4 15308829277
noncomputable def c3972tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdca8000f1740068007944952e001e5100000003281953603c64b000dc5f192c0000000060254b8000180003603c64b254dc5f192c
noncomputable def c3972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2984000038306e478be91a9b91e2fa4601500000e0c1b90007a46953000010380d90000a1ea5e4000287a9b90007a46
noncomputable def c3972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c3972tll c3972tlr
noncomputable def c3972trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x254b80f15cb000078af6df72a00f1bbf001a03c572c00280078a3bca80000e0c00000f1697dca80002e7e54c00078a3
noncomputable def c3972trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x372a3e2bdefdca878af77f72a00f17e30000f8af7bc1b91e2f8d3953717c572c0d900078d3a5e4001e34e9b91e2f8d3
noncomputable def c3972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3697219019) c3972trl c3972trr
noncomputable def c3972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1866700161923) c3972tl c3972tr
noncomputable def c3972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x45f101e278bc0038000), (unpackWindows 12 3 5 0x9536006e54c4a97dca94dc81b952f2036400340028000), c3972t⟩
theorem c3972tll_closed : every (GhostNGram.checkLocal c3972M c3972S 2) c3972tll.values = true := by
  decide +kernel
theorem c3972tlr_closed : every (GhostNGram.checkLocal c3972M c3972S 2) c3972tlr.values = true := by
  decide +kernel
theorem c3972tl_closed : every (GhostNGram.checkLocal c3972M c3972S 2) c3972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c3972tll c3972tlr (by decide +kernel) c3972tll_closed c3972tlr_closed
theorem c3972trl_closed : every (GhostNGram.checkLocal c3972M c3972S 2) c3972trl.values = true := by
  decide +kernel
theorem c3972trr_closed : every (GhostNGram.checkLocal c3972M c3972S 2) c3972trr.values = true := by
  decide +kernel
theorem c3972tr_closed : every (GhostNGram.checkLocal c3972M c3972S 2) c3972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3697219019) c3972trl c3972trr (by decide +kernel) c3972trl_closed c3972trr_closed
theorem c3972t_closed : every (GhostNGram.checkLocal c3972M c3972S 2) c3972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1866700161923) c3972tl c3972tr (by decide +kernel) c3972tl_closed c3972tr_closed
noncomputable def c3972 : VerifiedNonhalting4 := ⟨c3972M,
  GhostNGram.check_neverHalts c3972M c3972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3972t_closed)⟩
noncomputable def c3973M : Machine 4 := unpackMachine4 15308837277
noncomputable def c3973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e3033800cdc0334c00e0cf3000f1000c030300c33300f1
noncomputable def c3973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ffc03ffc0ffc0fff0cfcc003f300ccc0f30c3cf003f
noncomputable def c3973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c3973tl c3973tr
noncomputable def c3973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c3973t⟩
theorem c3973tl_closed : every (GhostNGram.checkLocal c3973M c3973S 2) c3973tl.values = true := by
  decide +kernel
theorem c3973tr_closed : every (GhostNGram.checkLocal c3973M c3973S 2) c3973tr.values = true := by
  decide +kernel
theorem c3973t_closed : every (GhostNGram.checkLocal c3973M c3973S 2) c3973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c3973tl c3973tr (by decide +kernel) c3973tl_closed c3973tr_closed
noncomputable def c3973 : VerifiedNonhalting4 := ⟨c3973M,
  GhostNGram.check_neverHalts c3973M c3973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3973t_closed)⟩
noncomputable def c3974M : Machine 4 := unpackMachine4 15308853277
noncomputable def c3974tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cc003c733cccc33033cc3cf30c330f0cc00330000c03030c0cc030cc
noncomputable def c3974tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300e0cc3b00cdff3c400cd300383cf1cf3c4ccf1033c70cf1f33c4fcf1
noncomputable def c3974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c3974tll c3974tlr
noncomputable def c3974trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f33cfcf30f3f03cc30f30cfcf0033300ccc0ce3cc3bf30ef0338c0f3
noncomputable def c3974trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc3fff33fffcfffcffffc3ff03fff03ffc00fc03ff30fff0fff
noncomputable def c3974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c3974trl c3974trr
noncomputable def c3974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c3974tl c3974tr
noncomputable def c3974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3974t⟩
theorem c3974tll_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974tll.values = true := by
  decide +kernel
theorem c3974tlr_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974tlr.values = true := by
  decide +kernel
theorem c3974tl_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c3974tll c3974tlr (by decide +kernel) c3974tll_closed c3974tlr_closed
theorem c3974trl_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974trl.values = true := by
  decide +kernel
theorem c3974trr_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974trr.values = true := by
  decide +kernel
theorem c3974tr_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c3974trl c3974trr (by decide +kernel) c3974trl_closed c3974trr_closed
theorem c3974t_closed : every (GhostNGram.checkLocal c3974M c3974S 2) c3974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c3974tl c3974tr (by decide +kernel) c3974tl_closed c3974tr_closed
noncomputable def c3974 : VerifiedNonhalting4 := ⟨c3974M,
  GhostNGram.check_neverHalts c3974M c3974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3974t_closed)⟩
noncomputable def c3975M : Machine 4 := unpackMachine4 15308909277
noncomputable def c3975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03800fdc03f4c00e0cf3000f1000c030300c33300f1
noncomputable def c3975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ffc03ffc0ffc0fff0c3cc33f3c00ccc033303cf003f
noncomputable def c3975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c3975tl c3975tr
noncomputable def c3975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c3975t⟩
theorem c3975tl_closed : every (GhostNGram.checkLocal c3975M c3975S 2) c3975tl.values = true := by
  decide +kernel
theorem c3975tr_closed : every (GhostNGram.checkLocal c3975M c3975S 2) c3975tr.values = true := by
  decide +kernel
theorem c3975t_closed : every (GhostNGram.checkLocal c3975M c3975S 2) c3975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c3975tl c3975tr (by decide +kernel) c3975tl_closed c3975tr_closed
noncomputable def c3975 : VerifiedNonhalting4 := ⟨c3975M,
  GhostNGram.check_neverHalts c3975M c3975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3975t_closed)⟩
noncomputable def c3976M : Machine 4 := unpackMachine4 15308917277
noncomputable def c3976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f4c00e0c3f400fdc03f4f0fd003c430cc0cf30f030000c03030fc0c300f1
noncomputable def c3976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fff0fff00ffcf03ffc0ff03ffc00fc30f30cfccc0333033b0033303cc303f
noncomputable def c3976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c3976tl c3976tr
noncomputable def c3976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0ccc00), c3976t⟩
theorem c3976tl_closed : every (GhostNGram.checkLocal c3976M c3976S 2) c3976tl.values = true := by
  decide +kernel
theorem c3976tr_closed : every (GhostNGram.checkLocal c3976M c3976S 2) c3976tr.values = true := by
  decide +kernel
theorem c3976t_closed : every (GhostNGram.checkLocal c3976M c3976S 2) c3976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c3976tl c3976tr (by decide +kernel) c3976tl_closed c3976tr_closed
noncomputable def c3976 : VerifiedNonhalting4 := ⟨c3976M,
  GhostNGram.check_neverHalts c3976M c3976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3976t_closed)⟩
noncomputable def c3977M : Machine 4 := unpackMachine4 15308941277
noncomputable def c3977tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc4c3f1c03c7f3cc003c403f1ccf3330cc0cf333030000c030300c330f3cc
noncomputable def c3977tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0ce0c338300ef03f4c00e3033800fdc03f4f3f10cfc733f1fcfc4c0fd
noncomputable def c3977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c3977tll c3977tlr
noncomputable def c3977trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f3c00ff33f3cc3cc33f33cfccc0f3f03cf00333c33bf0ce300cc30f3
noncomputable def c3977trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc3fff33fffcfffcffffc3ff03fff03fff00fc03ff30fff0fff
noncomputable def c3977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c3977trl c3977trr
noncomputable def c3977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c3977tl c3977tr
noncomputable def c3977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3977t⟩
theorem c3977tll_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977tll.values = true := by
  decide +kernel
theorem c3977tlr_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977tlr.values = true := by
  decide +kernel
theorem c3977tl_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c3977tll c3977tlr (by decide +kernel) c3977tll_closed c3977tlr_closed
theorem c3977trl_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977trl.values = true := by
  decide +kernel
theorem c3977trr_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977trr.values = true := by
  decide +kernel
theorem c3977tr_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c3977trl c3977trr (by decide +kernel) c3977trl_closed c3977trr_closed
theorem c3977t_closed : every (GhostNGram.checkLocal c3977M c3977S 2) c3977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c3977tl c3977tr (by decide +kernel) c3977tl_closed c3977tr_closed
noncomputable def c3977 : VerifiedNonhalting4 := ⟨c3977M,
  GhostNGram.check_neverHalts c3977M c3977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3977t_closed)⟩
noncomputable def c3978M : Machine 4 := unpackMachine4 15308805337
noncomputable def c3978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f33c380f13038ccc00c030c3f33033
noncomputable def c3978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3978t⟩
theorem c3978t_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978t.values = true := by
  decide +kernel
noncomputable def c3978 : VerifiedNonhalting4 := ⟨c3978M,
  GhostNGram.check_neverHalts c3978M c3978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3978t_closed)⟩
noncomputable def c3979M : Machine 4 := unpackMachine4 15308821357
noncomputable def c3979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333cc30d00c0ccc03c4c0e
noncomputable def c3979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3979t⟩
theorem c3979t_closed : every (GhostNGram.checkLocal c3979M c3979S 1) c3979t.values = true := by
  decide +kernel
noncomputable def c3979 : VerifiedNonhalting4 := ⟨c3979M,
  GhostNGram.check_neverHalts c3979M c3979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3979t_closed)⟩
noncomputable def c3980M : Machine 4 := unpackMachine4 15308853357
noncomputable def c3980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f33c3830d3038fcc00c0ccc03c7033
noncomputable def c3980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3980t⟩
theorem c3980t_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980t.values = true := by
  decide +kernel
noncomputable def c3980 : VerifiedNonhalting4 := ⟨c3980M,
  GhostNGram.check_neverHalts c3980M c3980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3980t_closed)⟩
noncomputable def c3981M : Machine 4 := unpackMachine4 15308901357
noncomputable def c3981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7cf10cf40f100c0cccf330cf1
noncomputable def c3981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccf3303bc0ec0cfcf3
noncomputable def c3981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3981tl c3981tr
noncomputable def c3981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3981t⟩
theorem c3981tl_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981tl.values = true := by
  decide +kernel
theorem c3981tr_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981tr.values = true := by
  decide +kernel
theorem c3981t_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3981tl c3981tr (by decide +kernel) c3981tl_closed c3981tr_closed
noncomputable def c3981 : VerifiedNonhalting4 := ⟨c3981M,
  GhostNGram.check_neverHalts c3981M c3981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3981t_closed)⟩
noncomputable def c3982M : Machine 4 := unpackMachine4 15308933357
noncomputable def c3982tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff003fc03ff00cfc03cf0cf3c333f0cc3c33f300c3c33c30000c33030cccc00cf0
noncomputable def c3982tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f4cc3d00fc73fcc003c40ff1cf33330cc0f3333f0ccf033330c0c33333cc
noncomputable def c3982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c3982tll c3982tlr
noncomputable def c3982trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf383fce0c338300e0f0383cce03ff403fd30ff4c0fd30cf4cf3d333f4cffd
noncomputable def c3982trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff333fccf3f303fc03ff330fc3cf3300fccf33330ccc3330c3ccc33f
noncomputable def c3982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3982trl c3982trr
noncomputable def c3982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c3982tl c3982tr
noncomputable def c3982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3982t⟩
theorem c3982tll_closed : every (GhostNGram.checkLocal c3982M c3982S 2) c3982tll.values = true := by
  decide +kernel
theorem c3982tlr_closed : every (GhostNGram.checkLocal c3982M c3982S 2) c3982tlr.values = true := by
  decide +kernel
theorem c3982tl_closed : every (GhostNGram.checkLocal c3982M c3982S 2) c3982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c3982tll c3982tlr (by decide +kernel) c3982tll_closed c3982tlr_closed
theorem c3982trl_closed : every (GhostNGram.checkLocal c3982M c3982S 2) c3982trl.values = true := by
  decide +kernel
theorem c3982trr_closed : every (GhostNGram.checkLocal c3982M c3982S 2) c3982trr.values = true := by
  decide +kernel
theorem c3982tr_closed : every (GhostNGram.checkLocal c3982M c3982S 2) c3982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3982trl c3982trr (by decide +kernel) c3982trl_closed c3982trr_closed
theorem c3982t_closed : every (GhostNGram.checkLocal c3982M c3982S 2) c3982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c3982tl c3982tr (by decide +kernel) c3982tl_closed c3982tr_closed
noncomputable def c3982 : VerifiedNonhalting4 := ⟨c3982M,
  GhostNGram.check_neverHalts c3982M c3982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3982t_closed)⟩
noncomputable def c3983M : Machine 4 := unpackMachine4 15308869437
noncomputable def c3983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e3c3bccd03c4ccd303bcfc3ff3c3c00c3c3033f3ffc
noncomputable def c3983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3fcfff30fffcf30fcf0f3c0cc0f333cf3f3
noncomputable def c3983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c3983tl c3983tr
noncomputable def c3983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3983t⟩
theorem c3983tl_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983tl.values = true := by
  decide +kernel
theorem c3983tr_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983tr.values = true := by
  decide +kernel
theorem c3983t_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c3983tl c3983tr (by decide +kernel) c3983tl_closed c3983tr_closed
noncomputable def c3983 : VerifiedNonhalting4 := ⟨c3983M,
  GhostNGram.check_neverHalts c3983M c3983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3983t_closed)⟩
noncomputable def c3984M : Machine 4 := unpackMachine4 15308949437
noncomputable def c3984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383cec3c4cfdf3f4cfcf3f0c3c00c3c30f0f00f1
noncomputable def c3984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ff33cfcf33f3bfcec0cc0ff
noncomputable def c3984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c3984tl c3984tr
noncomputable def c3984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3984t⟩
theorem c3984tl_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tl.values = true := by
  decide +kernel
theorem c3984tr_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tr.values = true := by
  decide +kernel
theorem c3984t_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c3984tl c3984tr (by decide +kernel) c3984tl_closed c3984tr_closed
noncomputable def c3984 : VerifiedNonhalting4 := ⟨c3984M,
  GhostNGram.check_neverHalts c3984M c3984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3984t_closed)⟩
noncomputable def c3985M : Machine 4 := unpackMachine4 15308813457
noncomputable def c3985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3f03b033f3cfc0d33c7cf1f3f0030c0c0cfc03c4c0e
noncomputable def c3985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3985t⟩
theorem c3985t_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985t.values = true := by
  decide +kernel
noncomputable def c3985 : VerifiedNonhalting4 := ⟨c3985M,
  GhostNGram.check_neverHalts c3985M c3985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3985t_closed)⟩
noncomputable def c3986M : Machine 4 := unpackMachine4 15308837457
noncomputable def c3986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30fffc0d303bcfc00c0cfc03c7033
noncomputable def c3986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3986t⟩
theorem c3986t_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986t.values = true := by
  decide +kernel
noncomputable def c3986 : VerifiedNonhalting4 := ⟨c3986M,
  GhostNGram.check_neverHalts c3986M c3986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3986t_closed)⟩
noncomputable def c3987M : Machine 4 := unpackMachine4 15308869457
noncomputable def c3987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333cfc0d00c0cfc03c4c0e
noncomputable def c3987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3987t⟩
theorem c3987t_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987t.values = true := by
  decide +kernel
noncomputable def c3987 : VerifiedNonhalting4 := ⟨c3987M,
  GhostNGram.check_neverHalts c3987M c3987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3987t_closed)⟩
noncomputable def c3988M : Machine 4 := unpackMachine4 15308877457
noncomputable def c3988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f37ccd0f37f0d03c7c0d3334cfc3fc3ff033c0030f0c3f30f3c0ffc
noncomputable def c3988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0cfcf3f3fcc3f3cfccc3fc3cf33303cf0333038f0e0ccccf3
noncomputable def c3988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3988tl c3988tr
noncomputable def c3988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3988t⟩
theorem c3988tl_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tl.values = true := by
  decide +kernel
theorem c3988tr_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tr.values = true := by
  decide +kernel
theorem c3988t_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3988tl c3988tr (by decide +kernel) c3988tl_closed c3988tr_closed
noncomputable def c3988 : VerifiedNonhalting4 := ⟨c3988M,
  GhostNGram.check_neverHalts c3988M c3988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3988t_closed)⟩
noncomputable def c3989M : Machine 4 := unpackMachine4 15308933457
noncomputable def c3989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333cfc3d00c0cfc03c4c0e
noncomputable def c3989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3989t⟩
theorem c3989t_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989t.values = true := by
  decide +kernel
noncomputable def c3989 : VerifiedNonhalting4 := ⟨c3989M,
  GhostNGram.check_neverHalts c3989M c3989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3989t_closed)⟩
noncomputable def c3990M : Machine 4 := unpackMachine4 15308805477
noncomputable def c3990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30ffcc0ef03bcfc00c0cfc03c7033
noncomputable def c3990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3990t⟩
theorem c3990t_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990t.values = true := by
  decide +kernel
noncomputable def c3990 : VerifiedNonhalting4 := ⟨c3990M,
  GhostNGram.check_neverHalts c3990M c3990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3990t_closed)⟩
noncomputable def c3991M : Machine 4 := unpackMachine4 15308869497
noncomputable def c3991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333c3bf0e3038ccdf33430efff3cfc3ff3c3c00c3c3033f00f1
noncomputable def c3991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3fcc3f3cfcccf303cf0f3f3cfff3
noncomputable def c3991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3991tl c3991tr
noncomputable def c3991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3991t⟩
theorem c3991tl_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991tl.values = true := by
  decide +kernel
theorem c3991tr_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991tr.values = true := by
  decide +kernel
theorem c3991t_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3991tl c3991tr (by decide +kernel) c3991tl_closed c3991tr_closed
noncomputable def c3991 : VerifiedNonhalting4 := ⟨c3991M,
  GhostNGram.check_neverHalts c3991M c3991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3991t_closed)⟩
noncomputable def c3992M : Machine 4 := unpackMachine4 15308949497
noncomputable def c3992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38fce3038cfdf3f43ce03c4cfcf3f0c3c00c3c30f0f30f1
noncomputable def c3992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03fccf3c0cfc33f3cf0ff
noncomputable def c3992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c3992tl c3992tr
noncomputable def c3992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3992t⟩
theorem c3992tl_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992tl.values = true := by
  decide +kernel
theorem c3992tr_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992tr.values = true := by
  decide +kernel
theorem c3992t_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c3992tl c3992tr (by decide +kernel) c3992tl_closed c3992tr_closed
noncomputable def c3992 : VerifiedNonhalting4 := ⟨c3992M,
  GhostNGram.check_neverHalts c3992M c3992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3992t_closed)⟩
noncomputable def c3993M : Machine 4 := unpackMachine4 15308853577
noncomputable def c3993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd0f34ffc3cf0cfc03c4cf03fc033000c0c303cc0c3c
noncomputable def c3993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03fcfccff30cff333c3cc3ce3c380cec0cccf3
noncomputable def c3993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3993tl c3993tr
noncomputable def c3993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3993t⟩
theorem c3993tl_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993tl.values = true := by
  decide +kernel
theorem c3993tr_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993tr.values = true := by
  decide +kernel
theorem c3993t_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3993tl c3993tr (by decide +kernel) c3993tl_closed c3993tr_closed
noncomputable def c3993 : VerifiedNonhalting4 := ⟨c3993M,
  GhostNGram.check_neverHalts c3993M c3993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3993t_closed)⟩
noncomputable def c3994M : Machine 4 := unpackMachine4 15308933577
noncomputable def c3994tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1cc0f030fccc3f0c3f0f0fc003f0000c03030c0fc0303c
noncomputable def c3994tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0033bfff1003f700fd0ffc73ff1c3fc4cff1f3fc4fff1
noncomputable def c3994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3994tll c3994tlr
noncomputable def c3994trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ce300cc33ceccf38f3cec0f38c3ce3033bc0ce00f3bc3ce
noncomputable def c3994trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fff0fffc0ff00fff03ff003ff00ffcc3cc003fc00fcc0ff
noncomputable def c3994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c3994trl c3994trr
noncomputable def c3994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c3994tl c3994tr
noncomputable def c3994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3994t⟩
theorem c3994tll_closed : every (GhostNGram.checkLocal c3994M c3994S 2) c3994tll.values = true := by
  decide +kernel
theorem c3994tlr_closed : every (GhostNGram.checkLocal c3994M c3994S 2) c3994tlr.values = true := by
  decide +kernel
theorem c3994tl_closed : every (GhostNGram.checkLocal c3994M c3994S 2) c3994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3994tll c3994tlr (by decide +kernel) c3994tll_closed c3994tlr_closed
theorem c3994trl_closed : every (GhostNGram.checkLocal c3994M c3994S 2) c3994trl.values = true := by
  decide +kernel
theorem c3994trr_closed : every (GhostNGram.checkLocal c3994M c3994S 2) c3994trr.values = true := by
  decide +kernel
theorem c3994tr_closed : every (GhostNGram.checkLocal c3994M c3994S 2) c3994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c3994trl c3994trr (by decide +kernel) c3994trl_closed c3994trr_closed
theorem c3994t_closed : every (GhostNGram.checkLocal c3994M c3994S 2) c3994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c3994tl c3994tr (by decide +kernel) c3994tl_closed c3994tr_closed
noncomputable def c3994 : VerifiedNonhalting4 := ⟨c3994M,
  GhostNGram.check_neverHalts c3994M c3994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3994t_closed)⟩
noncomputable def c3995M : Machine 4 := unpackMachine4 16588813237
noncomputable def c3995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03333cc3ffc3c4ccd00c300c03c4c0e
noncomputable def c3995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3995t⟩
theorem c3995t_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995t.values = true := by
  decide +kernel
noncomputable def c3995 : VerifiedNonhalting4 := ⟨c3995M,
  GhostNGram.check_neverHalts c3995M c3995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3995t_closed)⟩
noncomputable def c3996M : Machine 4 := unpackMachine4 16588813337
noncomputable def c3996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30ffcccd303b033c0300f100c0c3000300cd
noncomputable def c3996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3996t⟩
theorem c3996t_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996t.values = true := by
  decide +kernel
noncomputable def c3996 : VerifiedNonhalting4 := ⟨c3996M,
  GhostNGram.check_neverHalts c3996M c3996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3996t_closed)⟩
noncomputable def c3997M : Machine 4 := unpackMachine4 16588813397
noncomputable def c3997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd3038c0df034ccd03c4cf100c3030c033cf1
noncomputable def c3997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33cfcf3c0ccc33f0cc0ff
noncomputable def c3997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3997tl c3997tr
noncomputable def c3997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3997t⟩
theorem c3997tl_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tl.values = true := by
  decide +kernel
theorem c3997tr_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tr.values = true := by
  decide +kernel
theorem c3997t_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3997tl c3997tr (by decide +kernel) c3997tl_closed c3997tr_closed
noncomputable def c3997 : VerifiedNonhalting4 := ⟨c3997M,
  GhostNGram.check_neverHalts c3997M c3997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3997t_closed)⟩
noncomputable def c3998M : Machine 4 := unpackMachine4 16588813437
noncomputable def c3998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffc0ccccd3038cf303340f1c3c403c00c0c30c0f30cd
noncomputable def c3998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3998t⟩
theorem c3998t_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998t.values = true := by
  decide +kernel
noncomputable def c3998 : VerifiedNonhalting4 := ⟨c3998M,
  GhostNGram.check_neverHalts c3998M c3998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3998t_closed)⟩
noncomputable def c3999M : Machine 4 := unpackMachine4 16588813497
noncomputable def c3999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd303bcf13034ccd03c70f100c3030c0f0cf1
noncomputable def c3999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff3cc0ffc0ccc3333cf0ff
noncomputable def c3999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3999tl c3999tr
noncomputable def c3999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3999t⟩
theorem c3999tl_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999tl.values = true := by
  decide +kernel
theorem c3999tr_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999tr.values = true := by
  decide +kernel
theorem c3999t_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3999tl c3999tr (by decide +kernel) c3999tl_closed c3999tr_closed
noncomputable def c3999 : VerifiedNonhalting4 := ⟨c3999M,
  GhostNGram.check_neverHalts c3999M c3999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3999t_closed)⟩
noncomputable def c4000M : Machine 4 := unpackMachine4 16588813537
noncomputable def c4000tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc003f030fc3c3f0cc3c0f0f0000c0c0300c3c3f0f0
noncomputable def c4000tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f33ff03ffc3fff033fc3cff03cfc3f3f003fc03ff0
noncomputable def c4000tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c4000tlll c4000tllr
noncomputable def c4000tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff0c3fcf0ff00ffcf03f003fc003f300fc303f303fc
noncomputable def c4000tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0373ff13ffc7fff1cc3c40ff1f3ff000f10c3c43ff1
noncomputable def c4000tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c4000tlrl c4000tlrr
noncomputable def c4000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c4000tll c4000tlr
noncomputable def c4000trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3433cdccf34f3cd00f34c3cdcc334f0cdfc337c3cd
noncomputable def c4000trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf38300e3c03833cecff34ffcd33f37cfcd0ff37ffcd
noncomputable def c4000trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c4000trll c4000trlr
noncomputable def c4000trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ff30f33c3cff0f3300cfc0330ff38ffcefff3830f3
noncomputable def c4000trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff3cffff3ff33ffc33ff00ffcc3fff0fff33ff
noncomputable def c4000trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c4000trrl c4000trrr
noncomputable def c4000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c4000trl c4000trr
noncomputable def c4000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c4000tl c4000tr
noncomputable def c4000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4000t⟩
theorem c4000tlll_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000tlll.values = true := by
  decide +kernel
theorem c4000tllr_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000tllr.values = true := by
  decide +kernel
theorem c4000tll_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c4000tlll c4000tllr (by decide +kernel) c4000tlll_closed c4000tllr_closed
theorem c4000tlrl_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000tlrl.values = true := by
  decide +kernel
theorem c4000tlrr_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000tlrr.values = true := by
  decide +kernel
theorem c4000tlr_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c4000tlrl c4000tlrr (by decide +kernel) c4000tlrl_closed c4000tlrr_closed
theorem c4000tl_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c4000tll c4000tlr (by decide +kernel) c4000tll_closed c4000tlr_closed
theorem c4000trll_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000trll.values = true := by
  decide +kernel
theorem c4000trlr_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000trlr.values = true := by
  decide +kernel
theorem c4000trl_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c4000trll c4000trlr (by decide +kernel) c4000trll_closed c4000trlr_closed
theorem c4000trrl_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000trrl.values = true := by
  decide +kernel
theorem c4000trrr_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000trrr.values = true := by
  decide +kernel
theorem c4000trr_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c4000trrl c4000trrr (by decide +kernel) c4000trrl_closed c4000trrr_closed
theorem c4000tr_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c4000trl c4000trr (by decide +kernel) c4000trl_closed c4000trr_closed
theorem c4000t_closed : every (GhostNGram.checkLocal c4000M c4000S 2) c4000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c4000tl c4000tr (by decide +kernel) c4000tl_closed c4000tr_closed
noncomputable def c4000 : VerifiedNonhalting4 := ⟨c4000M,
  GhostNGram.check_neverHalts c4000M c4000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4000t_closed)⟩
noncomputable def c4001M : Machine 4 := unpackMachine4 16588813557
noncomputable def c4001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfc0ec0cfcf3f337cf133340f100c303c33c4c0e
noncomputable def c4001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4001t⟩
theorem c4001t_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001t.values = true := by
  decide +kernel
noncomputable def c4001 : VerifiedNonhalting4 := ⟨c4001M,
  GhostNGram.check_neverHalts c4001M c4001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4001t_closed)⟩
noncomputable def c4002M : Machine 4 := unpackMachine4 16588813597
noncomputable def c4002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333ccccd00c303c03c4c0e
noncomputable def c4002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4002t⟩
theorem c4002t_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002t.values = true := by
  decide +kernel
noncomputable def c4002 : VerifiedNonhalting4 := ⟨c4002M,
  GhostNGram.check_neverHalts c4002M c4002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4002t_closed)⟩
noncomputable def c4003M : Machine 4 := unpackMachine4 16588981217
noncomputable def c4003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337cf1c034ccd03c70f100c303000c4cf1
noncomputable def c4003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf3303bc0ec0cfcf3
noncomputable def c4003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4003tl c4003tr
noncomputable def c4003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4003t⟩
theorem c4003tl_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tl.values = true := by
  decide +kernel
theorem c4003tr_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tr.values = true := by
  decide +kernel
theorem c4003t_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4003tl c4003tr (by decide +kernel) c4003tl_closed c4003tr_closed
noncomputable def c4003 : VerifiedNonhalting4 := ⟨c4003M,
  GhostNGram.check_neverHalts c4003M c4003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4003t_closed)⟩
noncomputable def c4004M : Machine 4 := unpackMachine4 16590581217
noncomputable def c4004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff03330c8c0e33cf0f1c03403100c3c3003c4ccd
noncomputable def c4004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4004t⟩
theorem c4004t_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004t.values = true := by
  decide +kernel
noncomputable def c4004 : VerifiedNonhalting4 := ⟨c4004M,
  GhostNGram.check_neverHalts c4004M c4004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4004t_closed)⟩
noncomputable def c4005M : Machine 4 := unpackMachine4 16588989217
noncomputable def c4005tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf1f3c40f100c303030c70f1
noncomputable def c4005tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03b00e303b002f334fcdff37c02
noncomputable def c4005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4005tll c4005tlr
noncomputable def c4005trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cc0f3cf38033c0cf0f3
noncomputable def c4005trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffc0ff3fcfff300fc3ff
noncomputable def c4005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c4005trl c4005trr
noncomputable def c4005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c4005tl c4005tr
noncomputable def c4005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4005t⟩
theorem c4005tll_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tll.values = true := by
  decide +kernel
theorem c4005tlr_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tlr.values = true := by
  decide +kernel
theorem c4005tl_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4005tll c4005tlr (by decide +kernel) c4005tll_closed c4005tlr_closed
theorem c4005trl_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005trl.values = true := by
  decide +kernel
theorem c4005trr_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005trr.values = true := by
  decide +kernel
theorem c4005tr_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c4005trl c4005trr (by decide +kernel) c4005trl_closed c4005trr_closed
theorem c4005t_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c4005tl c4005tr (by decide +kernel) c4005tl_closed c4005tr_closed
noncomputable def c4005 : VerifiedNonhalting4 := ⟨c4005M,
  GhostNGram.check_neverHalts c4005M c4005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4005t_closed)⟩
noncomputable def c4006M : Machine 4 := unpackMachine4 16590589217
noncomputable def c4006tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c4c0d0334c3100c0c30f0c00f1
noncomputable def c4006tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec03b032f334fcdff37c32
noncomputable def c4006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4006tll c4006tlr
noncomputable def c4006trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cc0f3cf38033c0cf0f3
noncomputable def c4006trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffc0ff3fcfff300fc3ff
noncomputable def c4006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c4006trl c4006trr
noncomputable def c4006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c4006tl c4006tr
noncomputable def c4006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4006t⟩
theorem c4006tll_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006tll.values = true := by
  decide +kernel
theorem c4006tlr_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006tlr.values = true := by
  decide +kernel
theorem c4006tl_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4006tll c4006tlr (by decide +kernel) c4006tll_closed c4006tlr_closed
theorem c4006trl_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006trl.values = true := by
  decide +kernel
theorem c4006trr_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006trr.values = true := by
  decide +kernel
theorem c4006tr_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c4006trl c4006trr (by decide +kernel) c4006trl_closed c4006trr_closed
theorem c4006t_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c4006tl c4006tr (by decide +kernel) c4006tl_closed c4006tr_closed
noncomputable def c4006 : VerifiedNonhalting4 := ⟨c4006M,
  GhostNGram.check_neverHalts c4006M c4006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4006t_closed)⟩
noncomputable def c4007M : Machine 4 := unpackMachine4 16588997217
noncomputable def c4007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bcf13337ccd03c70f100c303030c4cf1
noncomputable def c4007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcf3f03b03333cf03f
noncomputable def c4007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4007tl c4007tr
noncomputable def c4007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4007t⟩
theorem c4007tl_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007tl.values = true := by
  decide +kernel
theorem c4007tr_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007tr.values = true := by
  decide +kernel
theorem c4007t_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4007tl c4007tr (by decide +kernel) c4007tl_closed c4007tr_closed
noncomputable def c4007 : VerifiedNonhalting4 := ⟨c4007M,
  GhostNGram.check_neverHalts c4007M c4007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4007t_closed)⟩
noncomputable def c4008M : Machine 4 := unpackMachine4 16590597217
noncomputable def c4008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c3030c70f1
noncomputable def c4008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff03fc0cccf3f3cc3ff
noncomputable def c4008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4008tl c4008tr
noncomputable def c4008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4008t⟩
theorem c4008tl_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008tl.values = true := by
  decide +kernel
theorem c4008tr_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008tr.values = true := by
  decide +kernel
theorem c4008t_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4008tl c4008tr (by decide +kernel) c4008tl_closed c4008tr_closed
noncomputable def c4008 : VerifiedNonhalting4 := ⟨c4008M,
  GhostNGram.check_neverHalts c4008M c4008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4008t_closed)⟩
noncomputable def c4009M : Machine 4 := unpackMachine4 16588853257
noncomputable def c4009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03333ccccd00c030c03c4c0e
noncomputable def c4009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4009t⟩
theorem c4009t_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009t.values = true := by
  decide +kernel
noncomputable def c4009 : VerifiedNonhalting4 := ⟨c4009M,
  GhostNGram.check_neverHalts c4009M c4009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4009t_closed)⟩
noncomputable def c4010M : Machine 4 := unpackMachine4 16588853337
noncomputable def c4010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f33c38fcd30380f100c030c3337033
noncomputable def c4010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4010t⟩
theorem c4010t_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010t.values = true := by
  decide +kernel
noncomputable def c4010 : VerifiedNonhalting4 := ⟨c4010M,
  GhostNGram.check_neverHalts c4010M c4010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4010t_closed)⟩
noncomputable def c4011M : Machine 4 := unpackMachine4 16588853397
noncomputable def c4011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0e3c38ccd00c030c03c4fcd
noncomputable def c4011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcccf3cccc0f3c3cc3f3
noncomputable def c4011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4011tl c4011tr
noncomputable def c4011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4011t⟩
theorem c4011tl_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011tl.values = true := by
  decide +kernel
theorem c4011tr_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011tr.values = true := by
  decide +kernel
theorem c4011t_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4011tl c4011tr (by decide +kernel) c4011tl_closed c4011tr_closed
noncomputable def c4011 : VerifiedNonhalting4 := ⟨c4011M,
  GhostNGram.check_neverHalts c4011M c4011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4011t_closed)⟩
noncomputable def c4012M : Machine 4 := unpackMachine4 16588853437
noncomputable def c4012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd03c4ccd0f34ff000c033033c033c
noncomputable def c4012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcf0f33c3b033cccccf3
noncomputable def c4012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4012tl c4012tr
noncomputable def c4012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4012t⟩
theorem c4012tl_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012tl.values = true := by
  decide +kernel
theorem c4012tr_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012tr.values = true := by
  decide +kernel
theorem c4012t_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4012tl c4012tr (by decide +kernel) c4012tl_closed c4012tr_closed
noncomputable def c4012 : VerifiedNonhalting4 := ⟨c4012M,
  GhostNGram.check_neverHalts c4012M c4012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4012t_closed)⟩
noncomputable def c4013M : Machine 4 := unpackMachine4 16588853457
noncomputable def c4013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c7f3c00c033c3cf00f1
noncomputable def c4013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccf3303bc0ec0cfcf3
noncomputable def c4013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4013tl c4013tr
noncomputable def c4013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4013t⟩
theorem c4013tl_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013tl.values = true := by
  decide +kernel
theorem c4013tr_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013tr.values = true := by
  decide +kernel
theorem c4013t_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4013tl c4013tr (by decide +kernel) c4013tl_closed c4013tr_closed
noncomputable def c4013 : VerifiedNonhalting4 := ⟨c4013M,
  GhostNGram.check_neverHalts c4013M c4013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4013t_closed)⟩
noncomputable def c4014M : Machine 4 := unpackMachine4 16588853537
noncomputable def c4014tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x195dc853000000077214c1483c01dc853001488594213c3d579940c84b0f55e7213212c00520772184f0f55e40c3212c00015c8616480f55e30c3212c0000177210c000000000003000000216500c0000001dc843000001594216480f55e84c3212c
noncomputable def c4014tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1578b40c30c851483e165755c5578b30c30c850004e165771b400130001dc6d20f4c000771b4520f0001d571000021859405400007210c501000010859405400000000c50120f55032165e083d584c859780000194031404520f32165055
noncomputable def c4014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 144951669709176) c4014tll c4014tlr
noncomputable def c4014trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xf55e0000070320f561859797801480000070320f54c859797800055dc8480e20f540000787883d542165e5e0001616502039578b5dc84c850001400002039578b85940c8555e2d940c3215578b72130c8555e2c7721321400051dc8480e
noncomputable def c4014trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x14865770f8720f5400076dec014800770f873d57994212d9cf55e40c84b673d57a13212d9cf55e72184b671483c01db4d5c0148421657430052218595d0c00058595db230000195db4c5c00050001db2300520c8595d0cf55e30c84b67
noncomputable def c4014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7787287) c4014trl c4014trr
noncomputable def c4014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 377731716156549) c4014tl c4014tr
noncomputable def c4014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x1c8615dc84772165086132140c84c3216577001dc86165085932166165785941c84c65032130c40c30c30c0001c0000), (unpackWindows 6 3 6 0x3d57883d51483c0148000140000), c4014t⟩
theorem c4014tll_closed : every (GhostNGram.checkLocal c4014M c4014S 2) c4014tll.values = true := by
  decide +kernel
theorem c4014tlr_closed : every (GhostNGram.checkLocal c4014M c4014S 2) c4014tlr.values = true := by
  decide +kernel
theorem c4014tl_closed : every (GhostNGram.checkLocal c4014M c4014S 2) c4014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 144951669709176) c4014tll c4014tlr (by decide +kernel) c4014tll_closed c4014tlr_closed
theorem c4014trl_closed : every (GhostNGram.checkLocal c4014M c4014S 2) c4014trl.values = true := by
  decide +kernel
theorem c4014trr_closed : every (GhostNGram.checkLocal c4014M c4014S 2) c4014trr.values = true := by
  decide +kernel
theorem c4014tr_closed : every (GhostNGram.checkLocal c4014M c4014S 2) c4014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7787287) c4014trl c4014trr (by decide +kernel) c4014trl_closed c4014trr_closed
theorem c4014t_closed : every (GhostNGram.checkLocal c4014M c4014S 2) c4014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 377731716156549) c4014tl c4014tr (by decide +kernel) c4014tl_closed c4014tr_closed
noncomputable def c4014 : VerifiedNonhalting4 := ⟨c4014M,
  GhostNGram.check_neverHalts c4014M c4014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4014t_closed)⟩
noncomputable def c4015M : Machine 4 := unpackMachine4 16588853557
noncomputable def c4015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f33c38fcd30380f100c033c3337033
noncomputable def c4015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4015t⟩
theorem c4015t_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015t.values = true := by
  decide +kernel
noncomputable def c4015 : VerifiedNonhalting4 := ⟨c4015M,
  GhostNGram.check_neverHalts c4015M c4015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4015t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
