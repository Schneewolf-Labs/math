import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part154
noncomputable def c181M : Machine 4 := unpackMachine4 15948868777
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d3c34ccdc3c4cf130c4f3103c4ff1
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cfce000f003033b0cec03830ecc38cce
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc03fcc0c0c30f0f03f
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 16076868777
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30e03380f330c40f100c3c3030f0ccd
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 16140868777
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fc0ce003830e00cc0f13034c3c00c3c3030c4ccd
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 16268868777
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c3c3030f3c31
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cf0f300fc0cecc38f0efc3b0ce
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 16396868777
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13034ffc30c40f10fc0c3c00c3c3003c0cfc
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0f30fcc03f03383ce3f3400e0c38033
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 16460868777
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10fc4cfc00c3c3030f0c31
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f300fc3ce003830e0338033
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 16588868777
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f300fc30e03380f330c40f100c3c3030f0ccd
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 15372876777
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfccce033b0ce00fccf103c70f1f0f0030f0c0c3c30c4ccd
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 16396908777
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f1c3c4cfdf3c0c3c00c3c3033c0c31
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffccec0cc03f033b0ce3ff7ffdf038cce
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 16588908777
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcf3c0cccf300ffc0e33f7cfd30c4030f0c0c3c03c40ce
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 15373412777
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc0ce3ff43c20f38c3d30c40f103f0030f0c0c3c0ff0cfd
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 15374212777
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c43c310f0f003fc03ff0f3f03ffc0fc30000c0f0303fcc0303c
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc0f0203f0800ce0fff40002003c430fd0f3f40c02
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 15375012777
noncomputable def c193tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff00fc00c3c3030f30fc
noncomputable def c193tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbcfd3ff4c3d30c40f1c3c4cfd
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c193tll c193tlr
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fff3803f03ff3cef3383cec338ff2ffc80ce3338fce
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tll.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tlr.values = true := by
  decide +kernel
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 15372948777
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fccfd03383ce30c40f100c3c3030f0c3d
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 15372956777
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f40ce00fcc3100c3c3030f00f1
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 16653172777
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20d300037150000000ca040005717281000aeae13701068dcaac8000aaae13720d30000281041aa52ab200002ab8bc00000eae2f00002800048c00000000601a628000180041a01baa60106b94aac8
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x83ab86a700200001a9c0082ab86a7041ae5565880005709816041aa5565881068dd5962041a0000c0a0d90dca555836401b95560d9294a5550020e5570d40080dd5c358364e5295540000009816
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2190826549) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xeae155c0dd572aaa5540370dca7294a5280018000), (unpackWindows 4 3 5 0x2008360d30000), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2190826549) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 16653188777
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033b0cecc08c020c08f0203340f1c3c4c3c00c0c30c0c70cd
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 16653252777
noncomputable def c198tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c979be6f21b25e6f9bc86c96fae6f2000066f9bc05c96fae6f20106beb9bc8041a01bea61725806fa986c9601bea61a628000180000000006016628000180000a00012300003eb9bc0
noncomputable def c198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x83655cdf2b64b95f37cad836437d72b60d3000379592e437d72b64b95737cad00017cdca04000000328100015cdca064b30000281000afae5370002e6f94dc834c0000a064b30003795
noncomputable def c198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70572284872) c198tll c198tlr
noncomputable def c198trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x41a37d6599725d7379665c9637d6599725800393e6c96000e4f9b258df596600015ca60581068000302000000260580085f37cb5002037d72d40085737cb55c960000c080005f29816
noncomputable def c198trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x92e59be577e0d966f95df92e4fae577e4b9006f5d7836401bd75e0d93eb95df0020fae5a9e4b9000058f00200001a9db25df37966041b5cde599725df37966041b7cde59800866f96a7
noncomputable def c198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1865583655270) c198trl c198trr
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257373592749) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdf2fae6f9bd7371bea01bc0018000), (unpackWindows 9 3 5 0x41b292e40040106b64b5c97069a4b30000), c198t⟩
theorem c198tll_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tll.values = true := by
  decide +kernel
theorem c198tlr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tlr.values = true := by
  decide +kernel
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70572284872) c198tll c198tlr (by decide +kernel) c198tll_closed c198tlr_closed
theorem c198trl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198trl.values = true := by
  decide +kernel
theorem c198trr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198trr.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1865583655270) c198trl c198trr (by decide +kernel) c198trl_closed c198trr_closed
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257373592749) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 16653268777
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033b0cecf08c020f08fc203f40f1c3c4c3c00c0c30c0c70fd
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 16653764777
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3308f0203080ce03c433c3cf003c00c033030f0c02
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 16654612777
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c830f2cc33400f10c33430320ccf0033c30cf0303c000c0f0303c0f0f33c
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003f0f33b3cce300fc30cecc33b3cf2033c83cf2003380cce
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 16654636777
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfccce033b0ce00fcc32c3c4ccdf0f0030f0c0c3c03c4cf2
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 16654692777
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cb3032003c430fdcc3f4c3fc0cff0303c000c0f03000ff0f3fc
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc3ffcff38003f300ff30ce03f3800ce0ffcb3ff20c3383fce
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 16654700777
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f403fd0ffc73ff10c3f4f3fc003c4303c000c0f0300cff00ff1
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc3ffcff38003f300ff30ce03f3800ce0c0cb30320c3383fce
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 16654716777
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff00ff0ce333b03f30cb0f133f4c3c00c3c3003c40ce
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 16654772777
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc033f0033830320c3c80cce3c034f031003c4303c000c3f0300ccf0f0cd
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 16654796777
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f034ccdf337c3100c3c3030f00f1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f33cbcf20338c3f
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 16654852777
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c800f1c03c4f0fd0cff333fc000c3f0300c0f0f031
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ffc003f300fc03ff03f3b0fce0033b00ce0c338cfce
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 16654876777
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7c3100c3c3030f00f1
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc03fc338ccef33b03f
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 16847364777
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff0f0fc0cff00ffc0c0f000fc000c0c0f003fc0c0fc
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f20c0cb303200fc80ff1003c433f1ccfc70032
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3b30ce0cf3b33cecc03800ce03fc83ff2cffc830ce
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffcc03fcff38c003000fcc0ff
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 16911364777
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x159adc580005663281039a0000e08000000b716000a7acd6300070007ab4000000006000001eb3180000a00016300000003281
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cd800076d78360000100c00700006af001c7acdabe0840000403000003d66e80e680f584e4210000100db040000403
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1857170704414) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7acc0038000), (unpackWindows 9 3 5 0x41b073600039b0681cd6c1104210840000), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1857170704414) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 17167364777
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc0cff00ffc33ff000fc000c00ff00c0f0c0fc
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcb33f203fc803f203fc43032cc0c833f2
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3b33ce03f3b30cecc03800ce0c33833ce
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03ffcc0ff3000c003f300fc03ff
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 17231364777
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc0cff00ffc33ff000fc000c00ff00c0f0c0fc
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2ccfc80ff20ffc803f203fc43032cc0c833f2
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00303f383fcecff3833ce0033830cecc33b33ce
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03ffcc0ffcc00c003f300fc03ff
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 17487364777
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc0cff00ffc33ff000fc000c00ff00c0f0c0fc
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcb33f203fc803f203fc43032cc0c833f2
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3b33ce03f3b30cecc03800ce0c33833ce
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03ffcc0ff300cc003f300fc03ff
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 17551364777
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc0cff00ffc33ff000fc000c00ff00c0f0c0fc
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2ccfc80ff20ffc803f203fc43032cc0c833f2
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03303f383fcecff3833ce0033830cecc33b33ce
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffcc03f3c0cff033000fcc0ff
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 17743364777
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffc303f033fc03ff0f03c000c00ff00c0f000fc
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cc0c803f20cfc80ff1003c430f1cc3c43032
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcecc33833ceccf3800ce0ffcb3ff2cc03830ce
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffcc03fcff38c033000fcc0ff
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 17807364777
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff0c3fc0cff00ffc003f0c0fc000c00ff00c0f003fc
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cc3c803f20cfcb3032003c40ff10c0c830f2
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcecc33833ceccf3800ce0ffcb3ff2cc03830ce
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffcc03fcff38c033000fcc0ff
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 2) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 17871364777
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc0cff00ffc33ff000fc000c00ff00c0f0c0fc
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2ccfc80ff20ffc803f203fc43032cc0c833f2
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03303f383fcecff3833ce0033830cecc33b33ce
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03ffcc0ffcc3cc003f300fc03ff
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 16655572777
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3fc8f3233c80ce0f340f10334c3c00c03303cf0c32
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 16655588777
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3fc8f3233c80ce30c80cd0f34f3c00c0c3c03c4332
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 16655652777
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa03dd350002deb74d45c177adeb01b05deb7ac0039b7adeb0170580f7ac06c1603deb0000000f7ab800000000600002800048c00017adeae00e680f7ac0
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20b80007bcd7360001ef340070007bb5001c7bd6ed400756f5bb573607bd6eb60b856f5bad00007bd4a0400056f528182e07bd6eb5cd856f5bad
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b059ef585e039a7bd6179b05800785e039a001e1797059ef585e00007ba5c5800056e97165c260000e09b09800038200000025c59705800785e
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20b85eb75d773617add75c0075eb76a782e003dd75dcd800f75d77360000267c00700006a76c175bd61780e6d6f585e82e0000267c00700f76a7
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582115543134) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61874373506) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f5b80f7adea7bd40038000), (unpackWindows 7 3 5 0xe6c20b8000e039ad82d7058000), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582115543134) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61874373506) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 16655668777
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62dc001ef35d370007bcd0018001eeb40061ef5bad00195bd6eb4000000328100007bd4a0400280f78d400000000600002800048c000b7ade35000056f5281
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf7ab200017adeac8000000961600007bc585800056f161603160000e096e9800038274dc7bd6f358b756f5bcd74dd5bd6f366e98000382
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698423593933) c222tll c222tlr
noncomputable def c222trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16e99ef575e9ba67bd5d796e9800775e9ba6001dd780c59ef575e5ba77adeaea6e9deb7aba5ba603deaea6e980f7aba03177adeae80c5800775e
noncomputable def c222trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18b75eb79d774dd7ade75c0065eb75c762dc03de75dd3700f79d774dc000267c00600005a75ba75bd5d7a6e9d6f575e62dc000267c00600f75c7
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53107185502) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53017017018) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f5b80f7adea7bd40038000), (unpackWindows 7 3 5 0x1374d6e9ba6e62dc00300c58000), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698423593933) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222trl.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222trr.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53107185502) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53017017018) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 18060852777
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20d300037150000000ca040005f15281000aebe13501068dcabc8000aabe13520d30000281041aa52af200002af8ac00000ebe2b00002800048c00000000601a628000180041a01bae60106b94abc8
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1068dd7963041aa55e58c106b9579630020abe1a9c106800030300200001a9c0083af86a70000002605a0d90dca55d836401b95760d9294a55d0020e55f0d40080dd7c358364e5295740005f09816
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2190834741) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xebe157c0dd772aea55c0370dca7294a5280018000), (unpackWindows 4 3 5 0x2008360d30000), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2190834741) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 18060932777
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21c6befbccc9f1afbef331b35befbccc0000fbeeb01735befbccc041afbef331735806fb986cd601bee61a628000180000000006016628000180000a0001230106806fb98
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x981600017da605b8d98df7dad9ae637df6b60d98df7dad002037df6d40005f752819acc000de560d30000281000afbed3526b300002810000000ca060d30003795
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3970360655052) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26b9800058f00200001a9d73580003039f397de78db9ce5f79e36041a0000c0d73e5f79e366cf97de78d80085f79e3683677de78bb8d9df79e2e04397de78da1ce5f79e36
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27c68df79efe71a37de7bc1068df79ef9f38fbedb9f9ce3efb6e7871a37de7bd73e3efb6e76cf8fbedb9f8d9806f5df6cd6000e6fe0d9806f5df0438fbedb9e1ce3efb6e7
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2213525159) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661235007022) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3efb1bee01bc0018000), (unpackWindows 19 3 5 0x1ce727ce439c6cf8b9f010e71b3836735cc008738d9f1b0e34106b66b5cd7069a6b30000), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3970360655052) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2213525159) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661235007022) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 18317764777
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3c0c0ce300ccc303c433c3cf003c00c033030f00c2
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 18318244777
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3c0cc030c0ccc30308f3c03c4c3c00c003c0cf00ce
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 18319364777
noncomputable def c227tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18b7c6b1aac7adf1ac6ab0002cab148c0018001aab000646b1aac000a00012300029ab148c000000006000001ab118000011ac4600002c6b148c
noncomputable def c227tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb2ed2ac6ab2cb7cab1aac62ed2ac6ab1ebb4ab1aac00192ac6ab18b7cab1aac62ed1ac6ab1ebb46b1aacb2ed1ac6ab1eb7cab1aac
noncomputable def c227tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3072989010604) c227tlll c227tllr
noncomputable def c227tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd58b2000158d62c800056232810000002585800056296167aec004aab2cbb0012aac7ade004aab2cb78012aac62ec004aab00000003281
noncomputable def c227tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd609563696f5d6358da5d9758d63680c582558da5bd60956cf97658255b3e5bd758d6cf9765d635b3e03160956cf80c5d6358da
noncomputable def c227tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53106400062) c227tlrl c227tlrr
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698525424300) c227tll c227tlr
noncomputable def c227trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc5d6357c75bd758d5f1c0c580d57c75bd60355f1d76580d57c700186ac569c00646b15a703160000c0d6f5800091b0018000169c0064ab15a7
noncomputable def c227trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ade6ac575deb780065d7b2de001975d8b79ab15d75bd6000252d765800094b03160955f1d6f582557c75d960955f1d8b780065d7
noncomputable def c227trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1607884560327) c227trll c227trlr
noncomputable def c227trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62df2ac575d8bb46b15d77aed1ac575ecbb46b15d762df1ac575deb7c6b15d762ec6ac575debb1ab15d7b2ec6ac575ecb7c6b15d7
noncomputable def c227trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb2ec004975ecb780125d762ec004975debb00125d7b2ed2ac575d8b780125d7b2df2ac575d8bb4ab15d77aed2ac575deb780125d7
noncomputable def c227trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110920529367) c227trrl c227trrr
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3072942872023) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1607796611290) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x255ac6a03540094ab18d626ac40030000), (unpackWindows 11 3 5 0x165d9ebb3176b2def5bd8b7800c5d96b7ac0c58000), c227t⟩
theorem c227tlll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlll.values = true := by
  decide +kernel
theorem c227tllr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tllr.values = true := by
  decide +kernel
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3072989010604) c227tlll c227tllr (by decide +kernel) c227tlll_closed c227tllr_closed
theorem c227tlrl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlrl.values = true := by
  decide +kernel
theorem c227tlrr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlrr.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53106400062) c227tlrl c227tlrr (by decide +kernel) c227tlrl_closed c227tlrr_closed
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698525424300) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trll.values = true := by
  decide +kernel
theorem c227trlr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trlr.values = true := by
  decide +kernel
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1607884560327) c227trll c227trlr (by decide +kernel) c227trll_closed c227trlr_closed
theorem c227trrl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trrl.values = true := by
  decide +kernel
theorem c227trrr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trrr.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110920529367) c227trrl c227trrr (by decide +kernel) c227trrl_closed c227trrr_closed
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3072942872023) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1607796611290) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 18319524777
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fff00c3ce300c03f03c80f10fc4c3c00c003c33f00ce
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 18319844777
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcfc300fccc3300cf030f0c0f23cf00f130f00300cc003c0cf00ce
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 18447364777
noncomputable def c230tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7af00a4eeb1eb78293bacc2de0a4eeb18bc0293bac000b3bcd2300060293bac000000006000004ef3180000a00012318b78293bac
noncomputable def c230tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x282934c47af13bceeb30bc4ef3bac00000a4e2c30b7cef3bac00193bceeb18b7cef3bac7adf3bceeb18bc4ef3bac
noncomputable def c230tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3349003451308) c230tlll c230tllr
noncomputable def c230tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc58014c3e0018001b0b800052779b2000179de6c800052696160001798ca040005271281000000258580005e69616
noncomputable def c230tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16f580149e25bd779df0f9785de77c3e03160052789785d277c3e5e1600530f80c5d277c3e5bd749df0f80c5de77c3e
noncomputable def c230tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577729477694) c230tlrl c230tlrr
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c230tll c230tlr
noncomputable def c230trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcc0000a1b5bd779de789785de779e203160000c0d785d2779e2001800527880c5d2779e25bd749de7880c5de779e2
noncomputable def c230trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc5de777cf031749ddf3d6f5d2777cf5e1749ddf3d6f580147cf00180a4d69c0064ef35a703160051f3d78580147cf
noncomputable def c230trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1610614183) c230trll c230trlr
noncomputable def c230trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eb782935df7af0000294f0bc0000a5362de0a4d77f0b78000a535e1779ddf3d8b78000a537ade000294d8bc0000a53
noncomputable def c230trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30bc4ef35dfc2df3bcd77d8bc4ef35df7af13bcd77d8b7cef35df62f00a4d77debc02935dfc2f00a4d77deb7cef35df
noncomputable def c230trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3347795490271) c230trrl c230trrr
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577828448207) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1616384182754) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f3bd27700293bcc1498000), (unpackWindows 11 3 5 0x185e1ebc3178c2def5bd8b7800c5e16b7ac0c58000), c230t⟩
theorem c230tlll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlll.values = true := by
  decide +kernel
theorem c230tllr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tllr.values = true := by
  decide +kernel
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3349003451308) c230tlll c230tllr (by decide +kernel) c230tlll_closed c230tllr_closed
theorem c230tlrl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlrl.values = true := by
  decide +kernel
theorem c230tlrr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlrr.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577729477694) c230tlrl c230tlrr (by decide +kernel) c230tlrl_closed c230tlrr_closed
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trll.values = true := by
  decide +kernel
theorem c230trlr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trlr.values = true := by
  decide +kernel
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1610614183) c230trll c230trlr (by decide +kernel) c230trll_closed c230trlr_closed
theorem c230trrl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trrl.values = true := by
  decide +kernel
theorem c230trrr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trrr.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3347795490271) c230trrl c230trrr (by decide +kernel) c230trrl_closed c230trrr_closed
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577828448207) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1616384182754) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 18636868777
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce30cc0f303c4ccd00c3c3030f030e
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 18636948777
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce33f7cfd03380f100c3c3030f30f1
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc33cf38fceff3bc33
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 18700852777
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc033f0c0cc00ce0333830f33c034f031003c4303c000c3f0300ccf0f0cd
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 18700868777
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd003b0f13034ccd30c7c3100c3c3030f00f1
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f300fc03330cc0f3fc380ce0c3b30e3c3b0ce
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 18700932777
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3800cec0338f0fd003c700f1fc3f4f0313cff3f3fc0cff00030fc0c0303cccff3f031
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fff03ff30fff30ff3c0fc30ff00ffff033fff383033cff38cfcef3f383fce3ff38003f
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 18700948777
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc338cfdf3f40cef0c40f100c3c3030f30f1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc33cf38fceff3bc33
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 18765764777
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0338c3303c403030f3c02
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 18767364777
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cec3c7c32033bcfc00c0c3c33f00f1
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc33cf38fceff3bc33
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 18957284777
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce30cc0f100c0c3c03f03c2
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 18957764777
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3fcc03f3ccc0ce30cccf303c40fc0ff0c3c00c03303cf03c2
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 18958244777
noncomputable def c241tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3167abeb319658007acc9d96001eb32d658007acc000b581d2300060007aac000000006000005607180000a00012317358007acc
noncomputable def c241tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d6b00f5b2e5cec03d6cb996b00f5b2e9dac03d6cbacb980f5b2e0001038ca040000009616000103a58580cb00f5b2e
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c241tll c241tlr
noncomputable def c241trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc59eb099f5cd6000267e765800099fb596000267ecb98000383000003d60c80c580003839ae60000e0c0001eb0383
noncomputable def c241trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcb1eaf5d765ac001d75e76b00075d7b5ac001d75ecb980075d70019581d69d96580f59bf62e603d5f0d73b00075d7
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1610614183) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1700748078) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7a9eb03d5f581c0038000), (unpackWindows 13 3 5 0x5ad69daccb5973b0196b2e60032d65cecb6596b9ac0c58000), c241t⟩
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tll.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlr.values = true := by
  decide +kernel
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trl.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trr.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1610614183) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1700748078) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 18958884777
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f10fcb0fc00c0c3c03f00f1
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fccceffc80cec33bcce
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 18959364777
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f6b00f5b2e62de03d6cb96fb00f5b2e0000002585800000032810001588ca0400056296167d96001eb300060007aac5bd6001eb30002800048c000000006000001eb1180000a7ac5232d658007acc
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7dac001d75ed6b00075d762de001d75c0061eb15a7031603d5f1d6fb00075d7b596000267d6f5800099f7d96000267deb98000383000003d62c80c58000383b2e60000e0c00600005a7
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121100053294) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ac40038000), (unpackWindows 10 3 5 0x2d6b3ed65becc5bc0065acb7d96b7ac0c58000), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121100053294) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 18959524777
noncomputable def c244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fc003c4f0fc0cff333fcc03f030fc000c0303c003f330fc
noncomputable def c244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ce00f3b03f230fc800ce0ffc73ff103fc70ff133fc403f2
noncomputable def c244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c244tll c244tlr
noncomputable def c244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cc3fcecff38303303f3b0fce30f3833ceccf38cfce
noncomputable def c244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ff30ffc30ffcc3fc03ff003ff00ff0c0ff303f3c0fcc0ff
noncomputable def c244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c244trl c244trr
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c244t⟩
theorem c244tll_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tll.values = true := by
  decide +kernel
theorem c244tlr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tlr.values = true := by
  decide +kernel
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c244tll c244tlr (by decide +kernel) c244tll_closed c244tlr_closed
theorem c244trl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244trl.values = true := by
  decide +kernel
theorem c244trr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244trr.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c244trl c244trr (by decide +kernel) c244trl_closed c244trr_closed
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 18959844777
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb5ac03d6cba6fb00f5b2e7dac03d6cb800044e96160001138ca0400000096165cde03d6cbad658007acc9bd6001eb31f658007acc000b589d23000000001800001589c600002800048c0018001eab00000003281
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d6b00075d79bec001d75df6b00075d762e603d5f1c00600005a70019589d69d73780075d7b596000267e6f5800099f7d96000267ecb9800038303160000e0deb9800038300007ac4e0c0c59eb199f
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005746) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf53d63589c0038000), (unpackWindows 11 3 5 0x16b59f6b4df662e6b9bc0065acb7d9737ac0c58000), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005746) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 19020852777
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33ccc333cccff30f340f10334c3c00c03303cf00ce
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 19020932777
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcf03f0c3fff03303f383033000fcf0fd03fc400fd0cff0003000fc0303c003c400ce
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 23053948777
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f340c2033833100c0cf030f00f1
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 23054028777
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc0ce0308cc233380f10cf4c3c00c0cf00cc43fd
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 23182244777
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f033830303c403030f00c2
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 23822244777
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfc3330338cce00fc0c203c4cf13cf003030f3c3cfcf0cc2
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 24845124777
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f03380c303c403030f0302
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 24846724777
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc0c30338cce330ccf10ccbc3c00c0c3c03c430e
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 25100868777
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fc0ce003830e00cc0f13034c3c00c3c3030c4ccd
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 25165764777
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33083cc20c3080cf1cc00b30c20ccf0033c30cf0c03c000c003300c0f000f1
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00cfc0cf3003ccc0f3333cc00ce03338330e0c03b300eccc38c033
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part154
