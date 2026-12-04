import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c2072M : Machine 4 := unpackMachine4 25068941277
noncomputable def c2072tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1f330fcc00c3c303333fcc
noncomputable def c2072tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fbffdc0f8c3e0ff73fdffc4cfdf3f4ffd
noncomputable def c2072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2072tll c2072tlr
noncomputable def c2072trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3fff8c33f3fb3fe3ffbc33
noncomputable def c2072trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c2072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2072trl c2072trr
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2072t⟩
theorem c2072tll_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tll.values = true := by
  decide +kernel
theorem c2072tlr_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tlr.values = true := by
  decide +kernel
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2072tll c2072tlr (by decide +kernel) c2072tll_closed c2072tlr_closed
theorem c2072trl_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072trl.values = true := by
  decide +kernel
theorem c2072trr_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072trr.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2072trl c2072trr (by decide +kernel) c2072trl_closed c2072trr_closed
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 25068941457
noncomputable def c2073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfd3ff00f100c3c3033f03f1
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f330f8cfe3ffbc3f
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2073t⟩
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tl.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 25068941477
noncomputable def c2074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4c3ef3f43fd3ff40f10fc4cfc00c3c303ff0cfd
noncomputable def c2074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fccffe33fbcfefffbc3f
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2074t⟩
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tl.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tr.values = true := by
  decide +kernel
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 2028949237
noncomputable def c2075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccf3ff83fecffbffef3f70f133f700c00c3c3003c4c3e
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2075t⟩
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  decide +kernel
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 2028949397
noncomputable def c2076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf30ccffefffbc3330f8cfdf3f700c00c3c3003c43fe
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2076t⟩
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  decide +kernel
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 2028949497
noncomputable def c2077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fffecff8ffe30ccc3e33f7cfd03c4030f0c303cc3c43fe
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2077t⟩
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  decide +kernel
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 2028949557
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cffef0f83fefffbcfdf3c4cfd03c4030f0c303c33c4c3e
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 2028949597
noncomputable def c2079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcf3333fc333ffbffe33ccc3e33f7cfdf0f0030f0c303c03c43fe
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2079t⟩
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  decide +kernel
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 3309269217
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccf3ff8c3e0ffbffe3308cfdf3f40f100c3c30c0f7cc2
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 3309429217
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc233f7cfd330b0f100c3c3003c703d
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc33333cffe30f83fecffbffe
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 3309589217
noncomputable def c2082tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70f100f403100c0c30f0c00f1
noncomputable def c2082tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30b0c23308c02c3f4cfdf3f40c2
noncomputable def c2082tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2082tll c2082tlr
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333f00ff0cc00f033fffecff8ffe30fb3c23f0bfc20ffb033
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2082t⟩
theorem c2082tll_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tll.values = true := by
  decide +kernel
theorem c2082tlr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tlr.values = true := by
  decide +kernel
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2082tll c2082tlr (by decide +kernel) c2082tll_closed c2082tlr_closed
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 3310069217
noncomputable def c2083tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c20ccf7333d3c3f4c0f1000c3f030003c7c03d
noncomputable def c2083tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cf3c0cc330fccc3c33fecc0f80cfe333fb33fe
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c2083t⟩
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tl.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tr.values = true := by
  decide +kernel
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 3310389217
noncomputable def c2084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfd330bcc2c3c703d00c3c3003c4cfd
noncomputable def c2084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3cccff0cc30fcff8ffefffb30f
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2084t⟩
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tl.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tr.values = true := by
  decide +kernel
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 3310869217
noncomputable def c2085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32f0f4cfdf3f40f1c3c703100c3c30f0c703d
noncomputable def c2085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc33f03c3fecff8cfef3c8c3ef3f8ffe
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2085t⟩
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tl.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tr.values = true := by
  decide +kernel
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 3311029217
noncomputable def c2086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cffef0f83fefffbcf2f3f4cf2c0f4030f0c00f133f4c3e
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2086t⟩
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  decide +kernel
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 3311189217
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cfdf3f4c3203c70f100c3c30c0c703d
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333cffe30f83fecffbffe
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 3311669217
noncomputable def c2088tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c3c30c0c70f1
noncomputable def c2088tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c2088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2088tll c2088tlr
noncomputable def c2088trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe30f8cfef3f8ff2f3c83f2cfcbff2
noncomputable def c2088trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3ffbffef0ccccf
noncomputable def c2088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2088trl c2088trr
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2088t⟩
theorem c2088tll_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tll.values = true := by
  decide +kernel
theorem c2088tlr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tlr.values = true := by
  decide +kernel
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2088tll c2088tlr (by decide +kernel) c2088tll_closed c2088tlr_closed
theorem c2088trl_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088trl.values = true := by
  decide +kernel
theorem c2088trr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088trr.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2088trl c2088trr (by decide +kernel) c2088trl_closed c2088trr_closed
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 3311829217
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccf3ff8c3e0ffbffe33c8cfdf3f40f100c3c30c0f7cf2
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 4588949217
noncomputable def c2090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fffecff8ffe30ccc3ef3f703ec3c4030f0c00f133f43fe
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2090t⟩
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  decide +kernel
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 5869269217
noncomputable def c2091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c2091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c033f0cf00fcff8ffeff08c3e0ffbffe
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2091t⟩
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tl.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tr.values = true := by
  decide +kernel
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 5869429217
noncomputable def c2092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2ff083c233f7cfdcf0b0f103f7c3000c0c3003c70fd
noncomputable def c2092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00fc0cfc33303cffefff83fe03fb0fecff8033
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2092t⟩
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  decide +kernel
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 5869589217
noncomputable def c2093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2ff083c233f7cfdcf0b0f103f7c3000c0c3003c70fd
noncomputable def c2093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc03c0cfc33c033f0ccffe0ffb3fefff800f
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2093t⟩
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tl.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tr.values = true := by
  decide +kernel
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 5870229217
noncomputable def c2094tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x722357959522800cd1d155357959400000c5017d95e55da22657957681490033475f65a817687d94205da22650817685590cd5d000000003002470000c00a1c0003008990cd5d02265a81768
noncomputable def c2094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x56a07df857e56a07272295a81c857e06a0727223508128015795f5672281a81c801508153e3d20cd40aa24833502a0050002439c8a05e56515f9579595c8a55e5650050cd3c9853cd4204a
noncomputable def c2094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 23589152101) c2094tll c2094tlr
noncomputable def c2094trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x89c420897e27033625f7dc420897dc8800d237892000283c53c00d2377dc0cd897d22800070389c5e56a2852400070389c6a06a29f71081a8a89c4206a29f71a81a8a7dc5e56a28f48000a0f
noncomputable def c2094trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x1c8a55dc97722817725c57e55dc97722357725dc8a56998315f357725c57e05dc9772281a660dc88d4198315f81a660e27179625f89c6a0897df7179625f155350660c57e569983
noncomputable def c2094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 135050830431) c2094trl c2094trr
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 360275838) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x5e56a042095a81a9578173573500cd003000), (unpackWindows 12 2 6 0x72215f89c7dc1558923d214f48a149005000), c2094t⟩
theorem c2094tll_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tll.values = true := by
  decide +kernel
theorem c2094tlr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tlr.values = true := by
  decide +kernel
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 23589152101) c2094tll c2094tlr (by decide +kernel) c2094tll_closed c2094tlr_closed
theorem c2094trl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trl.values = true := by
  decide +kernel
theorem c2094trr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trr.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 135050830431) c2094trl c2094trr (by decide +kernel) c2094trl_closed c2094trr_closed
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 360275838) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 5870389217
noncomputable def c2095tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8b14000e6754c50e6f9dd0000000ca04054800399d5314000e674b1b80737d062af37cdf418a3800018000000000600a93800018062ae01cdf40b1bcdf37d0
noncomputable def c2095tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb164df3a2a000b37ce3198a60073a2a2c5801ce8a98a64df3a2a0162f9be774002800048e016239be7754c53e6f9dd8b14f9be77400280738a6
noncomputable def c2095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2389359131101) c2095tll c2095tlr
noncomputable def c2095trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58be74bb3629801cd4fc0588e74bb35314f9d2ece2c53e74bb32c58000143d4c50e74bb353140000e0e2c500003836298000143e2c50e74bb3
noncomputable def c2095trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22c53e6f64f0162f9bd93e2c50e6f64f016239bd93d4c53e6f64f8b14000d93c058800364f629937cd4fcb164df353f5314000d93d4c50e6f64f
noncomputable def c2095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761820296511) c2095trl c2095trr
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796931) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f980737cde39bc0018000), (unpackWindows 8 3 5 0x16258b18a6458a531402a40028000), c2095t⟩
theorem c2095tll_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tll.values = true := by
  decide +kernel
theorem c2095tlr_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tlr.values = true := by
  decide +kernel
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2389359131101) c2095tll c2095tlr (by decide +kernel) c2095tll_closed c2095tlr_closed
theorem c2095trl_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095trl.values = true := by
  decide +kernel
theorem c2095trr_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095trr.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761820296511) c2095trl c2095trr (by decide +kernel) c2095trl_closed c2095trr_closed
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796931) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 5870869217
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c033f0cf00fcff8ffeffc8c3e0ffbffe
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 5871029217
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f233f7cfdcfcb0f103f7c3000c0c3003c70fd
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00fc0cfc33f03cffefff83fe33fbcfecff8033
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 5871189217
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c033f0cf00fcff8ffeffc8c3e0ffbffe
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 5871509217
noncomputable def c2099tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x558003ca57c18000f294000000328183243cff70005b8f3fdc00001538ca040078f3fdc02ae43cff7020c4800018000000000600ab480001800001ba9c603ab90f3fdc0
noncomputable def c2099tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001638002eea758ebc199fefb24002e7fbadd0001fdd4e099d5e7fbec97c199fefb24055e7fbec9bc18000f29400067fbabd5f579fefb2650667fbec9
noncomputable def c2099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544231267493) c2099tll c2099tlr
noncomputable def c2099trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1728000060f64a0000183e5060000483833a3cfd7b80558000483bc18000120cb780079fb22afa3cfd7b97280079fb2000a01e6eb80f80079fb264a001e7ecbabe8f3f5ee
noncomputable def c2099trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c1801e65fe506007997f5ca03cfd9bd7d5807997f675601e65fe0c90003867016e000e19cab967fb8570157fdd647c007e7fb857eae4000e19c0f80f3f66f
noncomputable def c2099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788126500367) c2099trl c2099trr
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 133650326) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3cff3fd8079feebba9c0018000), (unpackWindows 20 3 5 0x833bd5f4abe80b78325d5c8ab916f064a0b9400f8000fbc192831f0633ab5f5602ac0028000), c2099t⟩
theorem c2099tll_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tll.values = true := by
  decide +kernel
theorem c2099tlr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tlr.values = true := by
  decide +kernel
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544231267493) c2099tll c2099tlr (by decide +kernel) c2099tll_closed c2099tlr_closed
theorem c2099trl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trl.values = true := by
  decide +kernel
theorem c2099trr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trr.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788126500367) c2099trl c2099trr (by decide +kernel) c2099trl_closed c2099trr_closed
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 133650326) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 5871669217
noncomputable def c2100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f100c0c30f0c03f1
noncomputable def c2100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c2100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2100tll c2100tlr
noncomputable def c2100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c033c0cfc33cff8ffe33fbcfe0ffbffe
noncomputable def c2100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff03c0cfc33fccf
noncomputable def c2100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2100trl c2100trr
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2100t⟩
theorem c2100tll_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tll.values = true := by
  decide +kernel
theorem c2100tlr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tlr.values = true := by
  decide +kernel
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2100tll c2100tlr (by decide +kernel) c2100tll_closed c2100tlr_closed
theorem c2100trl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100trl.values = true := by
  decide +kernel
theorem c2100trr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100trr.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2100trl c2100trr (by decide +kernel) c2100trl_closed c2100trr_closed
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 5871829217
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3feffc8c3ecfcbcfd0fc8ff2c3f70f103f7c3000c0c3003c4cfd
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03c0333ffbffef0cf0cf
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 8428949237
noncomputable def c2102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f103c4f0cfc30cf1f0330f03033c3000c303003c030c
noncomputable def c2102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0ccffefffbc0ff3fbc3e33fbcfdffc4cfd30f83fe
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2102t⟩
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tl.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tr.values = true := by
  decide +kernel
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 8428949257
noncomputable def c2103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfc300f1c3c730c00c3c300c30f0c
noncomputable def c2103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cffe30f83fecffbffe
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2103t⟩
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tl.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tr.values = true := by
  decide +kernel
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 8428949337
noncomputable def c2104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdff300f1fc3030c3c33ccc3033ff00033f3000c3c30f3c3c0c
noncomputable def c2104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcfffcff33f3ccccffff83fe3ff8c3e3ff7ffd3cfbc33
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2104t⟩
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tl.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tr.values = true := by
  decide +kernel
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 8428949397
noncomputable def c2105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f4fcfd0fc33fff00cc3000f1ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c2105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33cff330303cfccf3f0cc3ffe3c0cc3c3e3fff4303e0cff8f333
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2105t⟩
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  decide +kernel
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 8428949457
noncomputable def c2106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4cf1f3c4f3c00c3c300cf3f3c
noncomputable def c2106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cffe30fbc3e0ffbffe
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2106t⟩
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tl.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tr.values = true := by
  decide +kernel
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 8428949497
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf00f133f433c00c3c30f0f0f3c
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fc330ff8ffefff8cf3
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 8428949537
noncomputable def c2108tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3ff030f3c3c03c3cf000c3c30fcc03f0
noncomputable def c2108tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfcfcf00fc33f03fc
noncomputable def c2108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2108tll c2108tlr
noncomputable def c2108trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe33f83fe3ff8c3ef3f4ffdfff4f3e
noncomputable def c2108trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fc0ffccfcf3ffcff0f
noncomputable def c2108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2108trl c2108trr
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2108t⟩
theorem c2108tll_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tll.values = true := by
  decide +kernel
theorem c2108tlr_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tlr.values = true := by
  decide +kernel
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2108tll c2108tlr (by decide +kernel) c2108tll_closed c2108tlr_closed
theorem c2108trl_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108trl.values = true := by
  decide +kernel
theorem c2108trr_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108trr.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2108trl c2108trr (by decide +kernel) c2108trl_closed c2108trr_closed
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 8428949597
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40f133f7cfc3cf3f3cfff3c3cffc0c3cfcc0030f0c0330f3c033c
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3c0cff3cfff3333ff33fffbc330ffbffd30f8f3e3ff80f3
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 9709589217
noncomputable def c2110tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x4d3003413514d34c00d04d4400000d04173d0137800036c9534de0000db250004c00d04d4400000000c5010000104104c653789000003000000000000c0052c9000003004de8400037500014b0000db25
noncomputable def c2110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1400002c3800000d05cf160137800dd6e1534de00375b85000010417180934d3000313790134c00cc4de40005003417650134c37504d4534d30dd413510134c000c4de534d300331379
noncomputable def c2110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 81836381009) c2110tll c2110tlr
noncomputable def c2110trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x4c375b51e804d30dd6d47a0004c00db51e804d30036d47a4d34c00db51e800130d041e420134c00dd790804d30000de424d34c000078c934d30000de324d34c0003790934d300375e42
noncomputable def c2110trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x4d35000dd41bd34de0000cc774d350000341bc01590000d06f0135000dd41bc000f0034105f000183410417d34de00000c0f0052c0000240d34de000009030137800d0850c04d40000d06f
noncomputable def c2110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 339556051637370) c2110trl c2110trr
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21478431022) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0xdd0d04000d00000c0000), (unpackWindows 8 3 6 0x4d37804de4d34c04d30004c014b000140000), c2110t⟩
theorem c2110tll_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tll.values = true := by
  decide +kernel
theorem c2110tlr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tlr.values = true := by
  decide +kernel
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 81836381009) c2110tll c2110tlr (by decide +kernel) c2110tll_closed c2110tlr_closed
theorem c2110trl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110trl.values = true := by
  decide +kernel
theorem c2110trr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110trr.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 339556051637370) c2110trl c2110trr (by decide +kernel) c2110trl_closed c2110trr_closed
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21478431022) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 9710229217
noncomputable def c2111tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c2111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x8f3fd3fff4f0fd030f4333d0fcf4fcfd
noncomputable def c2111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2111tll c2111tlr
noncomputable def c2111trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc33fe0fff83c3e00c0800c20c0f80cfe
noncomputable def c2111trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3f0f3ccccff330cc3cf0cf
noncomputable def c2111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c2111trl c2111trr
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2111t⟩
theorem c2111tll_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tll.values = true := by
  decide +kernel
theorem c2111tlr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tlr.values = true := by
  decide +kernel
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2111tll c2111tlr (by decide +kernel) c2111tll_closed c2111tlr_closed
theorem c2111trl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trl.values = true := by
  decide +kernel
theorem c2111trr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trr.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c2111trl c2111trr (by decide +kernel) c2111trl_closed c2111trr_closed
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 9711029217
noncomputable def c2112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cff4f0fd3f3f4333d003c40c3d0fcf7f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c2112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f3fccc330f3c33cfc330fff8f033033f800f20c0f83c3e0cff8f333
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2112t⟩
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tl.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tr.values = true := by
  decide +kernel
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 9711509217
noncomputable def c2113tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c2113tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3f43f3d3c3f40c3dfffc000f103fc4333d
noncomputable def c2113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c2113tll c2113tlr
noncomputable def c2113trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc33fe0fff83c3e3fff400f20c0f80cfe
noncomputable def c2113trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3f0f3ccccff330cc3cf0cf
noncomputable def c2113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c2113trl c2113trr
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2113t⟩
theorem c2113tll_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tll.values = true := by
  decide +kernel
theorem c2113tlr_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tlr.values = true := by
  decide +kernel
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c2113tll c2113tlr (by decide +kernel) c2113tll_closed c2113tlr_closed
theorem c2113trl_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113trl.values = true := by
  decide +kernel
theorem c2113trr_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113trr.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c2113trl c2113trr (by decide +kernel) c2113trl_closed c2113trr_closed
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 9711669217
noncomputable def c2114tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100fc7fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c2114tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf20c0f8fcfd3cff4fffd0ccf43f3d0c0f40c3d0f0f4f0fd
noncomputable def c2114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c2114tll c2114tlr
noncomputable def c2114trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff330c03cf0333f0ccf3330f3f833fe003f830fe033f83ffe
noncomputable def c2114trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cf0cf3f33cf3cf3cc3c3f0f0f03cfc0f0cc3cff0f
noncomputable def c2114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c2114trl c2114trr
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2114t⟩
theorem c2114tll_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114tll.values = true := by
  decide +kernel
theorem c2114tlr_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114tlr.values = true := by
  decide +kernel
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c2114tll c2114tlr (by decide +kernel) c2114tll_closed c2114tlr_closed
theorem c2114trl_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114trl.values = true := by
  decide +kernel
theorem c2114trr_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114trr.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c2114trl c2114trr (by decide +kernel) c2114trl_closed c2114trr_closed
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 10988949237
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbcf133f7cfdf0300f100c3030f0c0cf1
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccf3f3ccccf3ffbffe3cfbf3e0ffbc33
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 10988949337
noncomputable def c2116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8cfdf3f4c3e3033c0c00c3c3000300f1
noncomputable def c2116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333fffefcf83fe3ffbc33
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2116t⟩
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tl.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tr.values = true := by
  decide +kernel
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 10988949357
noncomputable def c2117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3ef0f803e30f833e33f4c3df0f7c0c00c3c3003c7cfd
noncomputable def c2117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f33cfcf3f03fffe30cc3fe33fbcfe3ffbc33
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2117t⟩
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tl.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tr.values = true := by
  decide +kernel
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 10988949377
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ef3f4c3ef0f80f100c3c30f030cfd
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333fffefcf83fe3ffbc33
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 10988949397
noncomputable def c2119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf803e30fbc3e03c4cfd00c3c30f033cfd
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3303fc0f30cfc330ff8ffefff8cf3
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2119t⟩
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 10988949437
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ef3f4c3e0cf80f100c3c30f0f0cfd
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fc330ff8ffefff8cf3
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 10988949497
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ef3f4c3e0cf80f100c3c30f0f0cfd
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fc330ff8ffefff8cf3
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 10988949537
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf8c3ef0f8cfd03c43f1f3f4ffcf3f03fcf0f0030f0c03f033f3ffc
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cff3ffccccf33cfffef0cc3fefcf8cfe3ffbcf3
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 10988949557
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ef3f4c3e0cf80f100c3c30f0f0cfd
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fc330ff8ffefff8cf3
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 10988949577
noncomputable def c2124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcf8c3ef0f833e03c4cfd00c3c30f0f3cfd
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3f03cccffffbc33f3f83fe3ff8cf3
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tl.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 10988949597
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ef3f4c3e0cf80f100c3c30f0f0cfd
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fc330ff8ffefff8cf3
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 12269429217
noncomputable def c2126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0fccc3ff30fc3c03c30000c03030fc0c3fc30
noncomputable def c2126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e3cff4fffd00f08f0fdfffc000f1003f4fcfd
noncomputable def c2126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c2126tll c2126tlr
noncomputable def c2126trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff333c0ccfc333cccc3ffe003f80cfe0cff80033
noncomputable def c2126trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf3c33cfccf3cf3c330f0c03c0c0f0f03c3f0f
noncomputable def c2126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c2126trl c2126trr
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2126t⟩
theorem c2126tll_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tll.values = true := by
  decide +kernel
theorem c2126tlr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tlr.values = true := by
  decide +kernel
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c2126tll c2126tlr (by decide +kernel) c2126tll_closed c2126tlr_closed
theorem c2126trl_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126trl.values = true := by
  decide +kernel
theorem c2126trr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126trr.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c2126trl c2126trr (by decide +kernel) c2126trl_closed c2126trr_closed
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 12270229217
noncomputable def c2127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0fccc3ff30fc3c03c30000c03030fc0c3fc30
noncomputable def c2127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x8f3fd3fff4f0fdfffc000f1003f4fcfd
noncomputable def c2127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c2127tll c2127tlr
noncomputable def c2127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc330fff800333c0cc3c3e03c0803c20c0f833fe
noncomputable def c2127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3f0f3fccc0c0f0cc3cf0cf
noncomputable def c2127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c2127trl c2127trr
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2127t⟩
theorem c2127tll_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tll.values = true := by
  decide +kernel
theorem c2127tlr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tlr.values = true := by
  decide +kernel
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c2127tll c2127tlr (by decide +kernel) c2127tll_closed c2127tlr_closed
theorem c2127trl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127trl.values = true := by
  decide +kernel
theorem c2127trr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127trr.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c2127trl c2127trr (by decide +kernel) c2127trl_closed c2127trr_closed
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 12271029217
noncomputable def c2128tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc3ff30fc3c3fcf00f0c3fc30000c03030fc0c3f330
noncomputable def c2128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f803f20c0f83c3e3f3f4f3fd003c400fd3c3f4fffd
noncomputable def c2128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2128tll c2128tlr
noncomputable def c2128trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03cff330003c300f3c0ccfc330cff83ffe000ccf333
noncomputable def c2128trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cf0cf3f33cf3cf3cc3c3f0f0f03cfc0f0cc3cff0f
noncomputable def c2128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c2128trl c2128trr
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2128t⟩
theorem c2128tll_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tll.values = true := by
  decide +kernel
theorem c2128tlr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tlr.values = true := by
  decide +kernel
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2128tll c2128tlr (by decide +kernel) c2128tll_closed c2128tlr_closed
theorem c2128trl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trl.values = true := by
  decide +kernel
theorem c2128trr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trr.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c2128trl c2128trr (by decide +kernel) c2128trl_closed c2128trr_closed
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 12271509217
noncomputable def c2129tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0fccc3ff30fc3c03c30000c03030fc0c3fc30
noncomputable def c2129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff4f0fd3f3f40ff103fc3fff0003c400fd
noncomputable def c2129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c2129tll c2129tlr
noncomputable def c2129trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0cc00333c0cc33fe00fc8303e0f0f83ffe
noncomputable def c2129trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3f0f3fccc0c0f0cc3cf0cf
noncomputable def c2129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c2129trl c2129trr
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2129t⟩
theorem c2129tll_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tll.values = true := by
  decide +kernel
theorem c2129tlr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tlr.values = true := by
  decide +kernel
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c2129tll c2129tlr (by decide +kernel) c2129tll_closed c2129tlr_closed
theorem c2129trl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129trl.values = true := by
  decide +kernel
theorem c2129trr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129trr.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c2129trl c2129trr (by decide +kernel) c2129trl_closed c2129trr_closed
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 12271669217
noncomputable def c2130tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c3f330ffcc03c30000c03030fc0c3fc30
noncomputable def c2130tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff4f0fd3f3f40ff1fcfc3fff0003c400fd
noncomputable def c2130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c2130tll c2130tlr
noncomputable def c2130trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0cc00333c0cc33fe00fc8303e0f0f83ffe
noncomputable def c2130trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3c3f0f3fccc0c0f0cc3cf0cf
noncomputable def c2130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c2130trl c2130trr
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2130t⟩
theorem c2130tll_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130tll.values = true := by
  decide +kernel
theorem c2130tlr_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130tlr.values = true := by
  decide +kernel
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c2130tll c2130tlr (by decide +kernel) c2130tll_closed c2130tlr_closed
theorem c2130trl_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130trl.values = true := by
  decide +kernel
theorem c2130trr_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130trr.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c2130trl c2130trr (by decide +kernel) c2130trl_closed c2130trr_closed
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 14828949237
noncomputable def c2131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7c0c00c3030f0c00f1
noncomputable def c2131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcffe30fbc3e0ffbffe
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2131t⟩
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  decide +kernel
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 14828949337
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3ff8c3e0ffbffe33f7c0c03c400c00c3c303033cfd
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 14828949357
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8cfdf3f4c3e03c4c3d00c3c30f033c3d
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 14828949377
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc3330f8cfdf3f7c0c00c3c3003c7c3e
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 14828949397
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0ccffefff8c3f30f8cfdf3f7c0c00c3c3003c43fe
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 14828949437
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cccfdf3f7c3c00c3c3003c4c3e
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 14828949497
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cccfdf3f7c3c00c3c3003c4c3e
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 14828949537
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe30f8cfe0ffbc33
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 14828949557
noncomputable def c2139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cccfdf3f7c3c00c3c3003c4c3e
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2139t⟩
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  decide +kernel
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 14828949577
noncomputable def c2140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2140t⟩
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  decide +kernel
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 14828949597
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cccfdf3f7c3c00c3c3003c4c3e
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 16109109217
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf00bcf1f0f4cfdf0c40f100c3030f0c0cf1
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff0ff8ffef0f8cfef3fbffe
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 16109269217
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00bc3d33f7cfdf0c40f100c3c30c0c70f1
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccffcff8ffe33fbcfe0ffbffe
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 16109429217
noncomputable def c2144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002f008cfdf3f400203c70f100c3c30f0c7c3d
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccffcff8ffe33fbcfe0ffbffe
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2144t⟩
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 16109589217
noncomputable def c2145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f70f130f7c3100c0c30f0c00f1
noncomputable def c2145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0b3c23f0bc02c3f4cfdf3f43c2
noncomputable def c2145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2145tll c2145tlr
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33ffc3ff0ccc3f03ffffecff8ffef3f80fec3f8cfe0ffb033
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2145t⟩
theorem c2145tll_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tll.values = true := by
  decide +kernel
theorem c2145tlr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tlr.values = true := by
  decide +kernel
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2145tll c2145tlr (by decide +kernel) c2145tll_closed c2145tlr_closed
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 16110069217
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cfdf3f7c0203c4c3d00c3c30f0c7c3d
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3ffbffe33fbcfe0ffbc33
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 16110229217
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0080f100c3c30f0c7c3d
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcffe33fbcfe0ffbffe
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 16110389217
noncomputable def c2148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0080f100c3c30f0c7c3d
noncomputable def c2148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2148t⟩
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tl.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tr.values = true := by
  decide +kernel
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 16110709217
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 16110869217
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 16111029217
noncomputable def c2151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2151t⟩
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tl.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tr.values = true := by
  decide +kernel
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 16111189217
noncomputable def c2152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2152t⟩
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  decide +kernel
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 16111669217
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 16111829217
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 16111989217
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 17388949217
noncomputable def c2156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cfcfd30f80f100c3c3033f7c3e
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2156t⟩
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  decide +kernel
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 18668949217
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc333ffbffef0ffcfd30f80f100c3c3033f43fe
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 21228949237
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73cc3f33fcc03330cc00c3c3000303cc
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffef0cccff0ffb3fe33f7cfd30f8ffe
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 21228949277
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdff300f1c3c43cccf300cc00c3c30c330fcc
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cfc3330ff3fe3ffb0fe30f80fe0ffbffe
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 21228949337
noncomputable def c2160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3033ff00033f3000c3c300cc3cf0
noncomputable def c2160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff33ccc0c30f0cfc303cc
noncomputable def c2160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2160tll c2160tlr
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffff3fccfcf333ffffe0ff8ffe30fbcfd3ff7ffd3cfbc33
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160tll_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tll.values = true := by
  decide +kernel
theorem c2160tlr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tlr.values = true := by
  decide +kernel
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2160tll c2160tlr (by decide +kernel) c2160tll_closed c2160tlr_closed
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 21228949377
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfbf03e0ccf8303e3c3f7f0fd3c0fbf3cc0cf30f3cc3c3300030fc0c3f00cfc33000f1
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fff3f33c3fc33f33c3cff0f33cfccf0333cffbf3feffcf80f3e0fcf8ff3e0cffbf033
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 21228949397
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f800f100fc4f0fd0c3303ccc000c3f030033c033cc
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3fc0f3f3fcfcf0ff3c0fc033f0f3f833fe3c0ccf33f
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 2) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 21228949437
noncomputable def c2163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c2163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcffef3f4c3e0ffbffe
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  decide +kernel
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 21228949457
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3ff8c3e0ffbffe33f7ffc03c43fc00c3c303ff3cfd
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 21228949477
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ffc03c4cfdf3f03fc00c3c3033f0ffc
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff0ff8ffef0f8cfef3fbffe
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 21228949497
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3ff8c3e0ffbffe33f7ffc03c43fc00c3c303ff3cfd
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 21228949537
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f133f3cfc00c3c300fc03fc
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe30f8cfe0ffbc33
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 21228949597
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00f10fc7cfc0ff03f000c3c3033f0ffc
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fccffe33f83fefffbc3f
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 22509429217
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf083fd3ff7ffd03f4cfd00c3c3003c7cfd
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc3303f83fe3ff8c3f
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 22509589217
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c230f83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cfc3f0ff8ffefff80ff
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 22510229217
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc023fff4000203ff4fcfd0cff43ffd003c7f3f0fffc3fc30000c3f030ffcc0f0fd
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3cffc3fff3f3fcff333c3fc33ff3c0cc0ffe0fff83c3e03f08303e0cff8fc33
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 22510389217
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd3fc00f100c3c3033c0cfd
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc3330f83fe3ff8333
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 22511029217
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ffdfff43f233f7cfd00c3c3003c43fd
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330ff8ffefffbc3f
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 22511509217
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd0fcbcfd0ff4ffd03c43f100c3c300fc0cfd
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc3333f83fe3ffbc3f
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 22511669217
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc3333f83fe3ffbc3f
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 23788949217
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffef0cfcfd30f80f100c3c3033f43fe
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 25068949237
noncomputable def c2177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70f133f7fcccf30fcc03c7cccc330cccc030030f0c000c03303cc
noncomputable def c2177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ffff333fc3ffcfcfc330fccffe0ffb3fefff8ff3
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2177t⟩
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  decide +kernel
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
