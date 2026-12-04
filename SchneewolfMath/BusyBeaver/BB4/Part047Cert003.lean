import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part047
noncomputable def c256M : Machine 4 := unpackMachine4 792780467
noncomputable def c256tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x56dacfb48015a27dad20002dacf83c2b5a013ed20056becfb48000a00220f0002d9ef83c000000004016728000100000a0001020002becf83c
noncomputable def c256tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8795000167bde540003def281000167bca060b3800279582ce0000a040000002281015afb5ad20056dad6b48015a27e6150000010f281
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23314000712) c256tll c256tlr
noncomputable def c256trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d9f26c1000afb49b04002bed67b5000b6b59ed405689f26c1000afb3ded405689f67b500016b3de54b05804fc9d016027e6ab4002d9f67b5
noncomputable def c256trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c160000e0c0583ed693e01616b5a4f8ad8004f96601616b3e4f805809f693e000afcd5b0405800005a20160fb3e4f805859f693e
noncomputable def c256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766322369) c256trl c256trr
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65861525) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x13f36b59f6b59f613ed6b3df67d9ef009e00200010000), (unpackWindows 6 3 5 0x5800ad2c17059c0028000), c256t⟩
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tll.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tlr.values = true := by
  decide +kernel
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23314000712) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256trl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trl.values = true := by
  decide +kernel
theorem c256trr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trr.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766322369) c256trl c256trr (by decide +kernel) c256trl_closed c256trr_closed
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 2) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65861525) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 795980467
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4ff1ffc403df3c43f103c70f133c73f1
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccc33f0cfcf3c03b0cef0c8f32fccb3ce
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 799180467
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf1f0c40f1c3c7cf1
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdc0f4c3df0f70fd
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333ccf0cefff7032c03b3ce
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 805580467
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c7c3103c4cf1
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0fecffb032cff4ffdfff703e
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 808780467
noncomputable def c260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f1c0c4c31f0c70f1
noncomputable def c260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c260tll c260tlr
noncomputable def c260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0fecffb032cff4ffdfff703e
noncomputable def c260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c260trl c260trr
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c260t⟩
theorem c260tll_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tll.values = true := by
  decide +kernel
theorem c260tlr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tlr.values = true := by
  decide +kernel
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c260tll c260tlr (by decide +kernel) c260tll_closed c260tlr_closed
theorem c260trl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260trl.values = true := by
  decide +kernel
theorem c260trr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260trr.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c260trl c260trr (by decide +kernel) c260trl_closed c260trr_closed
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 811980467
noncomputable def c261tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c261tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4ff1ffc403df3c43f103c70f133c73f1
noncomputable def c261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c261tll c261tlr
noncomputable def c261trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c261trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c3333fbcfe30fbc3ec3fb3fe
noncomputable def c261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c261trl c261trr
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c261t⟩
theorem c261tll_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tll.values = true := by
  decide +kernel
theorem c261tlr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tlr.values = true := by
  decide +kernel
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c261tll c261tlr (by decide +kernel) c261tll_closed c261tlr_closed
theorem c261trl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261trl.values = true := by
  decide +kernel
theorem c261trr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261trr.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c261trl c261trr (by decide +kernel) c261trl_closed c261trr_closed
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 824780467
noncomputable def c262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c7c3103c4cf1
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c262tll c262tlr
noncomputable def c262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0fecffb032cff4ffdfff703e
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c262t⟩
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tll.values = true := by
  decide +kernel
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tlr.values = true := by
  decide +kernel
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trl.values = true := by
  decide +kernel
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trr.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 831180467
noncomputable def c263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf1f0c40f1c3c7cf1
noncomputable def c263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c263tll c263tlr
noncomputable def c263trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdc0f4c3df0f4cfd
noncomputable def c263trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fec0cb03ec3f8c33
noncomputable def c263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c263trl c263trr
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c263t⟩
theorem c263tll_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tll.values = true := by
  decide +kernel
theorem c263tlr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tlr.values = true := by
  decide +kernel
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c263tll c263tlr (by decide +kernel) c263tll_closed c263tlr_closed
theorem c263trl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263trl.values = true := by
  decide +kernel
theorem c263trr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263trr.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c263trl c263trr (by decide +kernel) c263trl_closed c263trr_closed
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 1029580467
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c70cc00c7c0c0000c0030300cc
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf032003803dc3c4cf1f3c703d
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1032780467
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c70cc00c7c0c0000c0030300cc
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf032003803dc3c4cf1f3c703d
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 1045580467
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30313033030cc000c4f00000000c0000c000300c
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cf000e3003800fd00fc4003d0c0f4c032
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 1048780467
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c70cc00c7c0c0000c0030300cc
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf032003803dc3c4cf1f3c703d
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 1061580467
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c70cc00c7c0c0000c0030300cc
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf03200f803dc3c4cf1f3c703d
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 1064780467
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f330cc3333ccc3033c0c0000c00f0000cc
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f100c703130c70f1
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0fb0fecffb032cff4ffdfff403e
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 1093580467
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4031c0c40f1f030ccc0000c003033ccc
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e30cc0fdc3f7032ffc403d0fc73f13fc703d
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 1096780467
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4031c0c40f1f030ccc0000c003033ccc
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e30cc0fdc3f7032ffc403d0fc73f13fc703d
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1099980467
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1c0c40f1c3c4cccf330c0c0000c00f030031
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e30cf0fd00cb03200f703dcfc4ff1ffc40fd
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1103180467
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1c0c40f1c3c4cccf330c0c0000c00f030031
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cf0fdc0cb00e00f703dcfc4ff1ffc40fd
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 1109580467
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f13c3300031003c4300c0000030003c00030cc
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ccc00ef0038c0fd000f4303d003f4c032
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 1112780467
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc330300c0f030fcc03c303f0c0ff300f3003f003fc00fc00000000c000f0000f003f300
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc433f103fc400f10ccc4f33100fc43c310c0c4f0313cf303ccc3f33033cc000c4fc31
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c8c3fd300c83cfd033f4ccfd00ff4c0fd3ccf400fd3f0f4303d3c0f43c3d0ccf430fd
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf3ccccf30f3cc0cccccef333b3c3330338c30ef0c38cc0e3003bc00ef303bc0ce
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 1115980467
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff30031f030ccc0000c003033ccc
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3fc7ff100f43f1c3c4cf1f3c73f1
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff330cfc33f3cf0ce3ccbf32c03b3ce
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 1119180467
noncomputable def c277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3000310f330fccc0cf303c0c0c3303c000000030000c030f0cc
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f403fd0c3f40cfd333f4003d003f40ff100fc433f10ffc4c0fd
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c277tll c277tlr
noncomputable def c277trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0338ccce30c3bc30e3033bc00e33038c332300c8cc323003bcc0e
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f3cf3cc3333cccccf3330f0cf3c330c0cf30333c0ccfc33
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249038) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c277t⟩
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tll.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trl.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249038) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 1125580467
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4031c0c40f1f030ccc0000c003033ccc
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30cc0fdc3f7032ffc403d0fc73f13fc703d
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 1128780467
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c4c3103c4cf1
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0fecffb032cff4ffdfff703e
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 1131980467
noncomputable def c280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff30031f030ccc0000c003033ccc
noncomputable def c280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ff100f703d0fc73f1c3c4cf1f3c4ff1
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c280tll c280tlr
noncomputable def c280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb03230cbc32cff4ffd33f7cfd0ff7ffd
noncomputable def c280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333ffbffe30cfcfef0fb0fe33fb3fe
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c280t⟩
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tll.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tlr.values = true := by
  decide +kernel
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trl.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trr.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1135180467
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4031c0c40f1f030ccc0000c003033ccc
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30cc0fdc3f7032ffc403d0fc73f13fc703d
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 1144780467
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4031c0c40f1f030ccc0000c003033ccc
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30cc0fdc3f7032ffc403d0fc73f13fc703d
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 1151180467
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f33c0c0000c003030ccc
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf1c0c40f1c3c7cf1
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd00f703d03f43fd
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c0fb0fecff8cf3
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 1173580467
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032330c8003d000c400f1030f43f000c0303c000000030000cc003c0c
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f3cffcf30f3ccccf3f33cf3cccfcecc0ccccce33cc8c0ce30f3b3c33
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 1176780467
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00300c3c300fcc03cf00fc003cc00f0000000030000f000ff00
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d0c0f43f31003c403f10c0c43c310c3303ccc000c43331
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c38cf0e33cc8c00e33038c032330c800fd0ccf43f3d033f4c332
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3cffcf3f33cc3cf3cf3cc0cf3c3333338c3ce33f3b3333
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1192780467
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70f1c0c4c3103c4cf1
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7c3d00f703d30f40fd
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0fecffb03e3ff7ffdc0c80fe
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 1208780467
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4031c0c40f1f030ccc0000c003033ccc
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe30cf032c0f80feffc403d0fc73f13fc703d
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 8898380467
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032330c8003d000c400f1030f43f000c0303c000000030000cc003c0c
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cfccfcf3ff33333f3f33cc3cf3c3333ccb3033ccccf3cf3
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 2700467
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2cccb0f20cf40f100f70323c30fc03030f000000c003300031
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1295820467
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf03fc803ce0c3c8c032003c803f2000f40031003c4000c0000030000c0300032
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 2575820467
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f03233c83ce00c40f10000c00303003d
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 7695820467
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3c3003103c4f000000c000c00c0c
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3ce033f3f2cccb0f233c8ff2
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 8975820467
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c00c43313300fc00000c003c00c0c
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff20f380cfc3c8cf20cf7032cccb3f2
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 14095820467
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff03233c83ce00c40f10000c00303003d
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 20495820467
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c4c0c3c3003133003c00000c003c00fc0
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff20f380ffc3c8cf20cf7032cccb3f2
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 95820467
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4fc03030f0c0300cc00000c003c003c0
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f3f23fc83cecccb0f200f433dc0c8cf2
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 223820467
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3830303c8cf20fc80f100f4c0c0000c0000c7032
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 415820467
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cff20f38cf2cccb0f2cfc803d00c40f130300003000f003c33032
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 479820467
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cff20f38cf2cccb0f2cfc803d00c40f130300003000f003c33032
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 543820467
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c40f100f4c0c0000c003c00f0c
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cfc8ff20f38cf2ccc80f2c3c83f2
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 607820467
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf403103c4c0c0000c003c00f0c
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3ce000f3f2cccb0f233c8ff2
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 735820467
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030f0c00c4cc00000c003c00fc0
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cfc8ff20f3b0f20cf7032ccc8cf2
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 863820467
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccf03233c8ff200c40f10000c00303003d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 1055820467
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c300310300cc00000c003c00fc0
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf3f23fc83cecccb0f200f433dc0c8cf2
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 1119820467
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccff20f38cf2cccb0f2cfc803d00c40f130300003000f003c33032
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 1183820467
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f100f4c0c0000c003c00f0c
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccff20f383f203cb0f233cb3f2
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 1247820467
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f100f4c0c0000c003c00f0c
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccff2c3c8cf2cfc83ce
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 2607820467
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03c4cf1f3c7c0c0000c003030031
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333c3fec0c8cf2f3c8ffe
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 9007820467
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c40f100f4c0c0000c003c00f0c
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3fe333f3f2cccb0f233c8ff2
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 14127820467
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ff8cf2f3c8ffe00f403103c4c0c0000c00f033032
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 15407820467
noncomputable def c311tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf031003c7ffcc0ff30ffcc000c433cc3cf33f0000000030000c033f3cc
noncomputable def c311tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd30ff4f0fd0c3f730fdfc3f4003d3c0f4fff10ffc73ff1fffc7f03d
noncomputable def c311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c311tll c311tlr
noncomputable def c311trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0320c3c8fffd0fff73ffdffff40ffd33ff4f3fd0cff733fdfcff7cffd
noncomputable def c311trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfff3fffcc0fc30ffcc3ffc3fe33ff803fe303fbc0fe30ffbcffe
noncomputable def c311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c311trl c311trr
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c311t⟩
theorem c311tll_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tll.values = true := by
  decide +kernel
theorem c311tlr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tlr.values = true := by
  decide +kernel
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c311tll c311tlr (by decide +kernel) c311tll_closed c311tlr_closed
theorem c311trl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trl.values = true := by
  decide +kernel
theorem c311trr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trr.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c311trl c311trr (by decide +kernel) c311trl_closed c311trr_closed
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 127820467
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0f3003103c4c0c0000c0000300cc
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030c3f2c0c80f233c803e
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 255820467
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0f0f03233c80fe00c40f10000c00303003d
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 447820467
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0c00c4f000000c000c00c0c
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cff20ff8cf2c0cb332c3cb3f2
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 511820467
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c00c43313300fc00000c003c00c0c
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cfc8ff20ffb0f20cf7032ccc8cf2
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 575820467
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f100f4c0c0000c003c00f0c
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cfc8ff20ff8cf2ccc80f2c3c83f2
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 639820467
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f100f4c0c0000c003c00f0c
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0cff2c3c8cf2cfc83fe
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 831820467
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd0fc403df0f4fcc00c4c0c0000c0033300f1
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc3fecff8cf333cb03e3ff7ffdc0cb0fe
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 1087820467
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c3003133003c00000c003c00fc0
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3f23fc83fecccb0f200f433dc0c8cf2
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 1151820467
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c40f10fc4ccc0000c003030fcc
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fec0c8cf2c0f83fe
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 1215820467
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcf03233c83f200c40f10000c00303003d
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 1279820467
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf03233c83fe00c40f10000c00303003d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 1539180467
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccc3f30f03df3c403dc0cb0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 2819180467
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccc3f30f03df3c403dc0cb0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 7939180467
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00f7032330c0310000c0030300f1
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 10499180467
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c833200f4032c0c8f0c00c4f000000c0030300f1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f00f0c3f30f330cfc33ccb0f2030c00f
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 14339180467
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30f03df3c403dc0cb0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 20739180467
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f0c00c40f13300fc00000c003c00c0c
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcfc8cc3c0cb332c3c8fc3
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 23299180467
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f0c3f2330f03fc0c80f100f4c0c0000c0000c4cf2
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 387180467
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c30f0c00c4f000000c000c00c0c
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cfc8cc30f0f0f2c0cb33203c83f2
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 451180467
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3cfc8cc3ccc833dc0cb0f203c4f0c00c4f000000c00303003d
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 518380467
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4fc03030f0c0300cc00000c003c003c0
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f3f20c38cc3c0cb33203c403d0cf70f2
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 521580467
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc300f70320c380310000c0030300f1
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 524780467
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80f100f70323030f0c0000c003c00031
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0f3f203cb0f20fc830e
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 527980467
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f100f4c0c0000c003c00f0c
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c30ecccb0f2cfc80c3
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 534380467
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30c38cc3c3cb032cccb3f203c4f0c00c4f000000c00303003d
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 537580467
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30c38cc3c3cb032cccb3f203c4f0c00c4f000000c00303003d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 540780467
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c40f100f4c0c0000c003c00f0c
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f3f20ccb332c3c830e
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 543980467
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c40f100f4c0c0000c003c00f0c
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3000c0c3330f3f20ccb332c3c830e
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 550380467
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030f0c00c4cc00000c003c00fc0
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c33e330f0f20cf7032cccb3f2
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 553580467
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fcf8cc30cf803dc0c8f3e33c403103c4c0c0000c00f033cf1
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 559980467
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc300f70320cf80310000c0030300f1
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 566380467
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c300310300cc00000c003c00fc0
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cfc833e330f33200f433dc0cb0f2
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 569580467
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30cf8cc3c3cb032cccb3f203c4f0c00c4f000000c00303003d
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 572780467
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f100f4c0c0000c003c00f0c
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0f3f2ccc80f2c3c833e
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 575980467
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf403103c4c0c0000c003c00f0c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330f3f20ccb332c3c833e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 1859180467
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4fc03030f0c0300cc00000c003c003c0
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f3f2330cfc3c0cb33203c403d0cf70f2
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 3139180467
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f00f7032330c0310000c0030300f1
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 8259180467
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f330cfc3c3cb032cccb3f203c4f0c00c4f000000c00303003d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 9539180467
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f330cfc3c3cb032cccb3f203c4f0c00c4f000000c00303003d
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 10819180467
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c40f100f4c0c0000c003c00f0c
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f030ccc33f0c003cccb0f2cfc8303
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 14659180467
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030f0c00c4cc00000c003c00fc0
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0f0f20cf7032cccb3f2
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 15939180467
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f330c03dc0cbcc333c403103c4c0c0000c00f033cf1
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 21059180467
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c300310300cc00000c003c00fc0
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcfc8cc33f0f33200f433dc0cb0f2
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 22339180467
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f330cfc3c3cb032cccb3f203c4f0c00c4f000000c00303003d
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 23619180467
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f100f4c0c0000c003c00f0c
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330c3c33f0c00303cb0f2cfc8303
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 860780467
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333ccc0ec0c800ef0380f100f4c0c0000c0000c4032
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 892780467
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f30ffbc3e33f8ffec0c80f100f4c0c0000c0000c43f2
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 3459180467
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3cf03df3c403dc0cb0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 1052780467
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40f13c303cc00c43c03f00f000000c003300c0c
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc0ce0f380f3cccb0f20cf70320ccb3f2
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 1084780467
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40f13c303cc00c43c03f00f000000c003300c0c
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc0fe0ff8cf3c3c83f20cf7032cccb3f2
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 1158380467
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce33cc03dc0c800e03300310000c0030300f1
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 1161580467
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f133c40f1c3c7cf100c4cccf330c0c0000c00f033031
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccfce0f3b3ceff3b0fdc0cb03dffc403d03f700e
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 1164780467
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303cccf303383f200383ce00c80f100f4c0c0000c0000c7032
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 1174380467
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3ce33cf0f2c0cb332cfc80f13c300313c000003000300303003d
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 1177580467
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313030f0c00c4cc00000c003c00fc0
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cfc83ce33cf33200f433dc0cb0f2
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 1180780467
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f100f4c0c0000c003c00f0c
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fcf3f2cccb0f20fc83ce
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 1183980467
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f100f4c0c0000c003c00f0c
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ccccf30fcf3f203cb0f20fc83ce
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 1190380467
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4031c0c40f1f030ccc0000c003033ccc
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccffefff8cf3c0f83fe00f703dc0cb3fe
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 1193580467
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf130c40f1c3c7cf1
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdc0f4c3df0f4cfd
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc3fec0cb03ec3fb3fe
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 1206380467
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c3003133003c00000c003c00fc0
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cfc83fe33cf33200f433dc0cb0f2
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 1209580467
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c403103c7cf13f30cccf330c0c0000c00f033fcc
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccffe0ffb3fefffb032c0f8ffd00f43fdfff70fe
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 1212780467
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fcf0320fc83fe00c40f10000c00303003d
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 1215980467
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30fcf0320fc83fe00c40f10000c00303003d
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 8899180467
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccf33fcf0f2c0cb332cfc80f13c300313c000003000300303003d
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 10179180467
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313030f0c00c4cc00000c003c00fc0
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfc8cf33fcf33200f433dc0cb0f2
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 11459180467
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200c40f100f4c0c0000c003c00f0c
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f33fcc0f3cccb0f2cfc8cf3
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 21699180467
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c3003133003c00000c003c00fc0
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcfc8cf33fcf33200f433dc0cb0f2
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 24259180467
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fff0320fc8cf300c40f10000c00303003d
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1034380567
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4fc03030f0c0300cc00000c003c003c0
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f3000830203c403d0cf400e
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 139980567
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c0c0000c003030031
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f00e303b03200f703d00c800e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 206860567
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c403130c4c0c0000c00f000ccc
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30e000c03200f4c3d03f400e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 207500567
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4fc03030f0c0300cc00000c003c003c0
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3f2003800300c833203c403d0cf40f2
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 845100567
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc4cf10fc40f1c0c4c31c3c7cccf030cccf000000c000c003030031
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf0e0c3b30e00cf00e300800e03f403dc0f4c3dc3f4c0e
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 845260567
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c0c0000c003030031
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0e00cc00e00f703d300b00e
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 846700567
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f1c3c703103c4cf1f333c0c3333c000000c003030031
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c3830ecc38033c038c3200380fdc0f4c3dc3f4c0e
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 847500567
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc00c4c0c3c300cc0300cc00000c003c00fc0
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccccf23fc800e30c833203c403d0cf4f32
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 847660567
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff133c40f1c3c43f100c4cccf330c0c0000c00f033031
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300cf30e3c3b033303800ec03b0fdc0f40fd30c830e
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 795180567
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c4c0c3c30ccc3c03f000000c00f003cc0
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002003830e30f4f3d03c43f100f40fd
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 542860567
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c4c0c3c30ccc3c03f000000c00f003cc0
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc032003830e30f4f3d03c43f100f40fd
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 796940567
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4c0c3c30ccc3c03f000000c00f003cc0
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0fd003830e00f4c3d3cc40f10fc4f3d
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 861100567
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc00c4c0cc303cc03c333003c00c000003000f003f00
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc380333008f020038c3d3cf43f13cc40f100f40fd
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 862700567
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4c0c3c30ccc3c03f000000c00f003cc0
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf32003830e3cf40fd0fc403d30f4c32
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 106380567
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c0c0000c003030031
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c0f8c3ef0fbc0200f703d300803e
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 170380567
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c0c0000c003030031
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c0f8c3ef0fbc0200f703d300803e
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 426380567
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f4c0200f80310000c0030300f1
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 746380567
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c0c0000c003030031
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c0f8c3ef0fbc0200f703d300803e
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1066380567
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030f0c00c4cc00000c003c00fc0
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cc03e0cf4c023c0b033
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 171980567
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c0c0000c003030031
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0f8c3ef0fbc3200f703d30c803e
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 109420567
noncomputable def c400tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3031000c700313c33030cccc333f0cc0c030c00cf0030300000000c0003c003300c
noncomputable def c400tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303d000f7003d3cfc433f1ccfc7f3f130fc403f1c0fc4c0f1003c700f1f03c7c3f1
noncomputable def c400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c400tll c400tlr
noncomputable def c400trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03e000fb003e3c0083002cc00bf002300080002c0008c0fd003f700fdf03f7c002
noncomputable def c400trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c30ff0c30c30c3003cc00f30c33ccf8333ecccf8c33e00cfb033ef0cfbf33e
noncomputable def c400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c400trl c400trr
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c400t⟩
theorem c400tll_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tll.values = true := by
  decide +kernel
theorem c400tlr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tlr.values = true := by
  decide +kernel
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c400tll c400tlr (by decide +kernel) c400tll_closed c400tlr_closed
theorem c400trl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trl.values = true := by
  decide +kernel
theorem c400trr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trr.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c400trl c400trr (by decide +kernel) c400trl_closed c400trr_closed
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 111020567
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c430cc000c430313c000c00c00000c0000c000300c
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30c003e00cf830030c0c8f032000f4303d003f7f032
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 237100567
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c0c0000c003030031
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330fbc3e300c03e00f703dc00b03e
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part047
