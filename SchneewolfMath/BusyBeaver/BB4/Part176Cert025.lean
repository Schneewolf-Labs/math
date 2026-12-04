import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c2073M : Machine 4 := unpackMachine4 14505197217
noncomputable def c2073tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ff0ffc0cf000c3c30fcc3cf0
noncomputable def c2073tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337c0d03c7cf1ffc7f0d
noncomputable def c2073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2073tll c2073tlr
noncomputable def c2073trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2ff37c32fccbff2
noncomputable def c2073trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3fbffe0c0fc3f
noncomputable def c2073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2073trl c2073trr
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2073t⟩
theorem c2073tll_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tll.values = true := by
  decide +kernel
theorem c2073tlr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tlr.values = true := by
  decide +kernel
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2073tll c2073tlr (by decide +kernel) c2073tll_closed c2073tlr_closed
theorem c2073trl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073trl.values = true := by
  decide +kernel
theorem c2073trr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073trr.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2073trl c2073trr (by decide +kernel) c2073trl_closed c2073trr_closed
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 15145197217
noncomputable def c2074tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31f3c0ff0ffc00f000c3c30fcc0cf0
noncomputable def c2074tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdfc34ccdf337ff103c7cf10fc7c0d
noncomputable def c2074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2074tll c2074tlr
noncomputable def c2074trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbcf2ff37c32fccbff2
noncomputable def c2074trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc333f3f8ffefff8c3f
noncomputable def c2074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2074trl c2074trr
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2074t⟩
theorem c2074tll_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tll.values = true := by
  decide +kernel
theorem c2074tlr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tlr.values = true := by
  decide +kernel
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2074tll c2074tlr (by decide +kernel) c2074tll_closed c2074tlr_closed
theorem c2074trl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074trl.values = true := by
  decide +kernel
theorem c2074trr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074trr.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2074trl c2074trr (by decide +kernel) c2074trl_closed c2074trr_closed
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 15337197217
noncomputable def c2075tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f313fc3ff0f0c4cf000c3c30fcc3cf0
noncomputable def c2075tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f37f0df3c7ff1f034ccd
noncomputable def c2075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2075tll c2075tlr
noncomputable def c2075trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfef0f8f3efcfbff2f0cbf32f3c8c3e
noncomputable def c2075trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0ccc0f30fcfc3f
noncomputable def c2075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2075trl c2075trr
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2075t⟩
theorem c2075tll_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tll.values = true := by
  decide +kernel
theorem c2075tlr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tlr.values = true := by
  decide +kernel
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2075tll c2075tlr (by decide +kernel) c2075tll_closed c2075tlr_closed
theorem c2075trl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075trl.values = true := by
  decide +kernel
theorem c2075trr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075trr.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2075trl c2075trr (by decide +kernel) c2075trl_closed c2075trr_closed
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 15401197217
noncomputable def c2076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3ef0c8c3e0cffcf133340f100c3c3133c7ccd
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2076t⟩
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  decide +kernel
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 17065197217
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32ff37c320f34ccdf334fcdf037cf1ffc7f3100c3c3103c7f0d
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffffe0c0fc3ffcfbc3e3cfbff2f3c8ff230fbcfe
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 17705197217
noncomputable def c2078tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c00f0f0c40f1
noncomputable def c2078tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbfcdf0c83cdfc34ccdf334fcd
noncomputable def c2078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2078tll c2078tlr
noncomputable def c2078trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcf8c3ef3c8ff2ffcbc3e
noncomputable def c2078trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3ffbffe0ccfc3f
noncomputable def c2078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2078trl c2078trr
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2078t⟩
theorem c2078tll_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tll.values = true := by
  decide +kernel
theorem c2078tlr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tlr.values = true := by
  decide +kernel
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2078tll c2078tlr (by decide +kernel) c2078tll_closed c2078tlr_closed
theorem c2078trl_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078trl.values = true := by
  decide +kernel
theorem c2078trr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078trr.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2078trl c2078trr (by decide +kernel) c2078trl_closed c2078trr_closed
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 20521197237
noncomputable def c2079t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc30fe0c0fff0323c034f0cd0c0f800f103330f03100c300030003c0000c0033003f1
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2079t⟩
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079t.values = true := by
  decide +kernel
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 20521197277
noncomputable def c2080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c430f1fc0c7fccc3c0c400f1cf333cccc0f3330ccc000c00ccc33330fccc
noncomputable def c2080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfc333f30cfbc33ecccfcf03e00cfbf0323c337f0cd0c0fb033e
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2080t⟩
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tl.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tr.values = true := by
  decide +kernel
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 20521197297
noncomputable def c2081tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff313c0c4fc313ccc400cc000c000f0033c00ccc
noncomputable def c2081tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcd3c334fccd3cf34f30d00fc4f00d3f034ff0d
noncomputable def c2081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2081tll c2081tlr
noncomputable def c2081trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3efcfcbfff20c0fbf0f2ff0cbf332ffccbfcf2
noncomputable def c2081trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f00cfc333f03cfc0c3f0f3f8003f0c0fc3c3f
noncomputable def c2081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2081trl c2081trr
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2081t⟩
theorem c2081tll_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tll.values = true := by
  decide +kernel
theorem c2081tlr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tlr.values = true := by
  decide +kernel
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2081tll c2081tlr (by decide +kernel) c2081tll_closed c2081tlr_closed
theorem c2081trl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trl.values = true := by
  decide +kernel
theorem c2081trr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trr.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2081trl c2081trr (by decide +kernel) c2081trl_closed c2081trr_closed
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 20521197337
noncomputable def c2082tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33030c3c33f0c0030c0c00c033003c3c0c
noncomputable def c2082tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d0fc7ff1f0340f1f333c31fcc7cf1
noncomputable def c2082tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2082tll c2082tlr
noncomputable def c2082trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c2082trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe33fbcfe3ff8c3f
noncomputable def c2082tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2082trl c2082trr
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2082t⟩
theorem c2082tll_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tll.values = true := by
  decide +kernel
theorem c2082tlr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tlr.values = true := by
  decide +kernel
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2082tll c2082tlr (by decide +kernel) c2082tll_closed c2082tlr_closed
theorem c2082trl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082trl.values = true := by
  decide +kernel
theorem c2082trr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082trr.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2082trl c2082trr (by decide +kernel) c2082trl_closed c2082trr_closed
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 20521197377
noncomputable def c2083tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c7f3103c4ccc00c00f00333ccc
noncomputable def c2083tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37c0d0fc4ff1ffc7f0d
noncomputable def c2083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2083tll c2083tlr
noncomputable def c2083trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cfbff20ccbf32f3c8c3e
noncomputable def c2083trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3f8ffefffbc3f
noncomputable def c2083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2083trl c2083trr
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2083t⟩
theorem c2083tll_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tll.values = true := by
  decide +kernel
theorem c2083tlr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tlr.values = true := by
  decide +kernel
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2083tll c2083tlr (by decide +kernel) c2083tll_closed c2083tlr_closed
theorem c2083trl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083trl.values = true := by
  decide +kernel
theorem c2083trr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083trr.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2083trl c2083trr (by decide +kernel) c2083trl_closed c2083trr_closed
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 20521197437
noncomputable def c2084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc343f1ffc7c0dfcc40f133f3cfcf0c7cf1
noncomputable def c2084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2084tll c2084tlr
noncomputable def c2084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c2084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe33fbcfe3ff8c3f
noncomputable def c2084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2084trl c2084trr
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2084t⟩
theorem c2084tll_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tll.values = true := by
  decide +kernel
theorem c2084tlr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tlr.values = true := by
  decide +kernel
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2084tll c2084tlr (by decide +kernel) c2084tll_closed c2084tlr_closed
theorem c2084trl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084trl.values = true := by
  decide +kernel
theorem c2084trr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084trr.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2084trl c2084trr (by decide +kernel) c2084trl_closed c2084trr_closed
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 20521197457
noncomputable def c2085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4cfc00c00f003f3cfc
noncomputable def c2085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0dffc4c0df037f0d
noncomputable def c2085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2085tll c2085tlr
noncomputable def c2085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f8f3efcfbff2f0cbf32f3c8c3e
noncomputable def c2085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3ffbffe00ffc3f
noncomputable def c2085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2085trl c2085trr
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2085t⟩
theorem c2085tll_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tll.values = true := by
  decide +kernel
theorem c2085tlr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tlr.values = true := by
  decide +kernel
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2085tll c2085tlr (by decide +kernel) c2085tll_closed c2085tlr_closed
theorem c2085trl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085trl.values = true := by
  decide +kernel
theorem c2085trr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085trr.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2085trl c2085trr (by decide +kernel) c2085trl_closed c2085trr_closed
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 20521197477
noncomputable def c2086tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4cfc00c00f003f3cfc
noncomputable def c2086tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f37f0d0fc7ff1f034ccd
noncomputable def c2086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2086tll c2086tlr
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f3ffbffef0fccfe3cfbf3e30fbf32f3cbff2f0fbcfe
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2086t⟩
theorem c2086tll_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tll.values = true := by
  decide +kernel
theorem c2086tlr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tlr.values = true := by
  decide +kernel
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2086tll c2086tlr (by decide +kernel) c2086tll_closed c2086tlr_closed
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 20521197497
noncomputable def c2087tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4cfc00c00f003f3cfc
noncomputable def c2087tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f37f0d0fc7ff1f034ccd
noncomputable def c2087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2087tll c2087tlr
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f3ffbffef0fccfe3cfbf3e30fbf32f3cbff2f0fbcfe
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2087t⟩
theorem c2087tll_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tll.values = true := by
  decide +kernel
theorem c2087tlr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tlr.values = true := by
  decide +kernel
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2087tll c2087tlr (by decide +kernel) c2087tll_closed c2087tlr_closed
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 20521197537
noncomputable def c2088tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc00c00f00fc0cfc
noncomputable def c2088tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d33343f1fcc40f1f3c7ff1
noncomputable def c2088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2088tll c2088tlr
noncomputable def c2088trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbcf2ff37c32fccbff2
noncomputable def c2088trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3f8ffefffbc3f
noncomputable def c2088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2088trl c2088trr
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2088t⟩
theorem c2088tll_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tll.values = true := by
  decide +kernel
theorem c2088tlr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tlr.values = true := by
  decide +kernel
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2088tll c2088tlr (by decide +kernel) c2088tll_closed c2088tlr_closed
theorem c2088trl_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088trl.values = true := by
  decide +kernel
theorem c2088trr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088trr.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2088trl c2088trr (by decide +kernel) c2088trl_closed c2088trr_closed
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 20521197557
noncomputable def c2089tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf34f0cd3f334f30d3c034fc0d3fc3400f13ccc4ff313c0c40030003f00cfc3f0c403f1
noncomputable def c2089tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc3c3f0ccfc3cfe0f0f830fe0c0fffff2ff3cbf3f2ffccbf032ff0cbf332fc3c8303e
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2089t⟩
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tl.values = true := by
  decide +kernel
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tr.values = true := by
  decide +kernel
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 20521197577
noncomputable def c2090tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4cfc00c00f003f3cfc
noncomputable def c2090tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8fcdff34ccdffc7c0dfc37ccd
noncomputable def c2090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2090tll c2090tlr
noncomputable def c2090trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcf8c3ef3c83f2ffcbc3e
noncomputable def c2090trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0ff8ffefffbc3f
noncomputable def c2090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2090trl c2090trr
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2090t⟩
theorem c2090tll_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tll.values = true := by
  decide +kernel
theorem c2090tlr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tlr.values = true := by
  decide +kernel
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2090tll c2090tlr (by decide +kernel) c2090tll_closed c2090tlr_closed
theorem c2090trl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090trl.values = true := by
  decide +kernel
theorem c2090trr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090trr.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2090trl c2090trr (by decide +kernel) c2090trl_closed c2090trr_closed
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 22185197217
noncomputable def c2091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff37c32f3340cd3334fcdf037cf1ffc7f3100c3c3103c7f0d
noncomputable def c2091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc30330fc33ff3f8f3efcf8c3ef3cbff2f0fbffe
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2091t⟩
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tl.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tr.values = true := by
  decide +kernel
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 22825197217
noncomputable def c2092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8fcdff34ccdfc340cdf337ff1f3c43f1fcc403003c3c3103c7c0d
noncomputable def c2092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ffff8333f0ffcfefcf8cfef0fbcf2ffc8c3e3cf8ffe
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2092t⟩
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  decide +kernel
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 23081197217
noncomputable def c2093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30343f1ffc40f100c3c31fcc7cf1
noncomputable def c2093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbfcdf0cbccd3c37f0d3334fcd
noncomputable def c2093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2093tll c2093tlr
noncomputable def c2093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbf3e03fbc3ef3cbff230f8f3e
noncomputable def c2093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3ffbffe00ffc3f
noncomputable def c2093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2093trl c2093trr
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2093t⟩
theorem c2093tll_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tll.values = true := by
  decide +kernel
theorem c2093tlr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tlr.values = true := by
  decide +kernel
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2093tll c2093tlr (by decide +kernel) c2093tll_closed c2093tlr_closed
theorem c2093trl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093trl.values = true := by
  decide +kernel
theorem c2093trr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093trr.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2093trl c2093trr (by decide +kernel) c2093trl_closed c2093trr_closed
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 24745197217
noncomputable def c2094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0df3c7ff1f037f3100c0330f0c40f1
noncomputable def c2094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc32f334fcdff37f32
noncomputable def c2094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2094tll c2094tlr
noncomputable def c2094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3c330ffffe3cfbf3ef3f80c3
noncomputable def c2094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c2094trl c2094trr
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2094t⟩
theorem c2094tll_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tll.values = true := by
  decide +kernel
theorem c2094tlr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tlr.values = true := by
  decide +kernel
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2094tll c2094tlr (by decide +kernel) c2094tll_closed c2094tlr_closed
theorem c2094trl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trl.values = true := by
  decide +kernel
theorem c2094trr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trr.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c2094trl c2094trr (by decide +kernel) c2094trl_closed c2094trr_closed
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 25385197217
noncomputable def c2095tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c43f1ffc7f3100c03f0f0c40f1
noncomputable def c2095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffcbfcd3337ccd3f37c32
noncomputable def c2095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2095tll c2095tlr
noncomputable def c2095trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffff80f30fcfcfe3cfbf3e33f8ffe
noncomputable def c2095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c2095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2095trl c2095trr
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2095t⟩
theorem c2095tll_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tll.values = true := by
  decide +kernel
theorem c2095tlr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tlr.values = true := by
  decide +kernel
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2095tll c2095tlr (by decide +kernel) c2095tll_closed c2095tlr_closed
theorem c2095trl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trl.values = true := by
  decide +kernel
theorem c2095trr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trr.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2095trl c2095trr (by decide +kernel) c2095trl_closed c2095trr_closed
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 7721213397
noncomputable def c2096t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03ff0320c0f8000f3c0c400f1000c0300cfc030f0fd
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2096t⟩
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096t.values = true := by
  decide +kernel
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 20521213397
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c400f1fc3303cccff333fcf0fc033f0f0000c3f030033c030cc
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfc30fe0f3f8f03f3cff7f0323c0f4f33d3c3f4303e
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 7721213597
noncomputable def c2098tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ebbc2aeaac2a6e09c2ab2ebbbaaeaac000a09c2a90a9bbaaeaac2a6f0abaab2eb6800099c000aeabaa9000042ae180000000006000003aae1802a5a0002670002c2aeaa4
noncomputable def c2098tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1533856ee5375ce15bb901535756ee5375d5d5bb95dd75756ee405480076954dd6001da54000000328101520000a0577580002810001570ca057758007695
noncomputable def c2098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211430136492) c2098tll c2098tlr
noncomputable def c2098trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a6f0ab975aebbc2ae5d6baee0001738a9bbaae5d6baeeeab9758002800048e000aeab9238a9280003824dd6004ef057758013bc1baca0000e08002c2ae48e
noncomputable def c2098trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4dd73855d7d775ce1575f4dd75755d7d775d5d575f01533855d7d37580138375dd6004e0dc0004e15717baee09c175800055d57170152004e0dc054d5d575f
noncomputable def c2098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728939038166) c2098trl c2098trr
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612171008953) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x13856aea801304e10ab9d570000), (unpackWindows 7 3 5 0x175dca9baeeb4dd602a40028000), c2098t⟩
theorem c2098tll_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tll.values = true := by
  decide +kernel
theorem c2098tlr_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tlr.values = true := by
  decide +kernel
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211430136492) c2098tll c2098tlr (by decide +kernel) c2098tll_closed c2098tlr_closed
theorem c2098trl_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098trl.values = true := by
  decide +kernel
theorem c2098trr_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098trr.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728939038166) c2098trl c2098trr (by decide +kernel) c2098trl_closed c2098trr_closed
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612171008953) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 20521213597
noncomputable def c2099tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc43ffcffff0f031fc3f033fc000c00ff0fc0f3f3fc
noncomputable def c2099tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0ff3cffc0fff0c0f833fe3cff4fffdfc0c83ffe
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2099t⟩
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tl.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tr.values = true := by
  decide +kernel
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 7721237537
noncomputable def c2100tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3fcf030fc0f3f0fc3c000c00ff03c0f0f33c
noncomputable def c2100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffd3c3f4fcfd3cff400f13f0c4f3313fcc40ff1
noncomputable def c2100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c2100tll c2100tlr
noncomputable def c2100trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3efcfcbfff20c0fbf0f2ff0cbf332ffccbfcf2
noncomputable def c2100trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcffc33ffccffcf3ff30f0fffbf00fff03fff0f
noncomputable def c2100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2100trl c2100trr
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2100t⟩
theorem c2100tll_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tll.values = true := by
  decide +kernel
theorem c2100tlr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tlr.values = true := by
  decide +kernel
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c2100tll c2100tlr (by decide +kernel) c2100tll_closed c2100tlr_closed
theorem c2100trl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100trl.values = true := by
  decide +kernel
theorem c2100trr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100trr.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2100trl c2100trr (by decide +kernel) c2100trl_closed c2100trr_closed
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 11945237217
noncomputable def c2101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e000c00f33f7cfd00c3c3103c7c32
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2101t⟩
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  decide +kernel
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 20521237297
noncomputable def c2102tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cc03f30fff03c33033cc3cfc00ff0000c0f0f00cfc03ff0
noncomputable def c2102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff4f3fd03ff43ffd03fc4f0fd3ff30f031003c433fd
noncomputable def c2102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2102tll c2102tlr
noncomputable def c2102trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc0ff3c3fff0fff00fff03f0c0f833fe0fff8c0ff
noncomputable def c2102trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffffcfff0fffcfffffcffc0ffff0ffc33ff3cffccfff
noncomputable def c2102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50175) c2102trl c2102trr
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2102t⟩
theorem c2102tll_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tll.values = true := by
  decide +kernel
theorem c2102tlr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tlr.values = true := by
  decide +kernel
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2102tll c2102tlr (by decide +kernel) c2102tll_closed c2102tlr_closed
theorem c2102trl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trl.values = true := by
  decide +kernel
theorem c2102trr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trr.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50175) c2102trl c2102trr (by decide +kernel) c2102trl_closed c2102trr_closed
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 20521237337
noncomputable def c2103tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff30fccc3cf303f0c000c00c0c0cc30f0cc
noncomputable def c2103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff4fcfd3cff400f13f0c4f3313fcc4f0fd
noncomputable def c2103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c2103tll c2103tlr
noncomputable def c2103trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fbf3f2fffcbf0f2ff0cbf332ffccbfcf2
noncomputable def c2103trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffffcfffcfffff3ffc0fffc3ffccfff0ff
noncomputable def c2103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c2103trl c2103trr
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2103t⟩
theorem c2103tll_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tll.values = true := by
  decide +kernel
theorem c2103tlr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tlr.values = true := by
  decide +kernel
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c2103tll c2103tlr (by decide +kernel) c2103tll_closed c2103tlr_closed
theorem c2103trl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trl.values = true := by
  decide +kernel
theorem c2103trr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trr.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c2103trl c2103trr (by decide +kernel) c2103trl_closed c2103trr_closed
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 20521237377
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcf3efcfbc3ef0c8c3e0cf8cfd33c7cf1f0c40303333ccc03c7cfd
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 20521237537
noncomputable def c2105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc43ffc3fff0f0310cff0f3fc000c00ff03c3f00ffc
noncomputable def c2105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffff03ffc3fff3ff0c0f833fe3cff4fffdfc0c83ffe
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2105t⟩
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  decide +kernel
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 20521237557
noncomputable def c2106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff40ffd3c3f400f103fc433fd3fff00ffc0fff033fc000c0f0fc3cff0f031
noncomputable def c2106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffffffffcffc33ff3cffc3fff3c3fc3ffefc0fc303e3fff7f0320cffbf0ff
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2106t⟩
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tl.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tr.values = true := by
  decide +kernel
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 20521237577
noncomputable def c2107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fef0c8c3e3ff80f133f7cfc00c0cfcf0c7cfd
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2107t⟩
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  decide +kernel
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 24745237217
noncomputable def c2108tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5df609c735577dcfb1cd501571abee8577dbeafcd55df71abf3540003d032810156001da5405580002810000000060000055e81800000000ca04055beafba1
noncomputable def c2108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55f5797000138d5e5cabbf635dbe0000fabd00c00046af403000b57a1638abbd5f5dbe5df7dec7354ab28000382000a0001638abbce35dbe
noncomputable def c2108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1614328569045) c2108tll c2108tlr
noncomputable def c2108trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2fbcc6bdec7bef33ef7b1efbc8013ec7bef209f7b1efbcbebdec7bef357d7afefbcce35ebf000b1abeabc0028271aaf0156004e2defbcf635ebf
noncomputable def c2108trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabbd7b1aef2aefdec6bbd77dd7bd8e75df7def639cabbcfb1aef5df6faf639d77dc6bd8e7bef3def7b1c055f6357df5df609f639d77dcfbd8e7
noncomputable def c2108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3280507494087) c2108trl c2108trr
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736184240543) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x3bded7bd9f7b1af5f5e827dec6b38d6afa8013ef635ec67d882718d5efabeaf40000), (unpackWindows 5 3 5 0x2efb2aee02ac0028000), c2108t⟩
theorem c2108tll_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tll.values = true := by
  decide +kernel
theorem c2108tlr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tlr.values = true := by
  decide +kernel
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1614328569045) c2108tll c2108tlr (by decide +kernel) c2108tll_closed c2108tlr_closed
theorem c2108trl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108trl.values = true := by
  decide +kernel
theorem c2108trr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108trr.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3280507494087) c2108trl c2108trr (by decide +kernel) c2108trl_closed c2108trr_closed
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736184240543) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 25385237217
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0cff8f3fd3fff7f032003c40ff1000c00ff03c0c4f0fd
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33ff03fcff03f3c3fcf3ff
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 1321253397
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe03c3cf0fdfc0c8303e3c0c400f1000c003f00cf300ff1
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 2601253397
noncomputable def c2111t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c303e3c3f7f0320c3f800f100fc433cc000c030cc3c0c4f03d
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2111t⟩
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  decide +kernel
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 3881253397
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe03c3ff03200fc8303e003c40ff1000c033cc3c0c4f0fd
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 7721253397
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd3f0c4ff31003c43fcc000c00c300cf30f031
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ffffc8303e0f0fbff323fff7f032ff0cbf3f2
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 9001253397
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0c0f833fefc0c80cfd3f3f43f3203fc40c31003c433cc000c003f03c0c4f0fd
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 10281253397
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfd3fcc400f13c3f4f031000c033cc0ff30fc31
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ffffc8303e0f0fbff32fc0c80c32ff0cbf3f2
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 14121253397
noncomputable def c2116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff10ff30f031003c43ff0000c033f003fc033cc
noncomputable def c2116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc33fe0fffbf0323cff40ffd3fff4303e
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2116t⟩
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tl.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tr.values = true := by
  decide +kernel
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 15401253397
noncomputable def c2117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc7f3f1fc3c400f13c3c433f13c0c4f3ccfcf33f0cc000c0f0cc0cf33f031
noncomputable def c2117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfcf33ffccfc3f3ffc3fbf03e3c3fbf0323c3f7f0fd0c0f8333f
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2117t⟩
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tl.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tr.values = true := by
  decide +kernel
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 16681253397
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fd003c40ff13c3f43fcc000c00ff00cf30f031
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc33fe0fff83ff23fff7f0320cfc8303e
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 20521253397
noncomputable def c2119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d3c0c400f100fc43ccc000c00cf00c33033cc
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc3cfe00cfc303e3fcf4f0fdfc0c830fe
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2119t⟩
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119tl.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 23081253397
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33d003c403f13c0f433cc000c030cc0f330f031
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc3cfe00cfc303e3c3f7f032033c830fe
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 2601253597
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f400f103fc43ffc000c00ff00cff0f031
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c33fe0fffbf0323cff40ffd3fff4303e
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 7721253597
noncomputable def c2122tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2aba80f19ac01520000a06abac66e9acaaeae9ba6b0a9ac66e9ac2a6a03c66b0002ba6e9a4000b19ba6900003a6e18000000000600000366e180000a03b6690a9aba6e9ac
noncomputable def c2122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15278ceae53559e33ab90153374eae5355cdd3ab95d57374eae40549db3ab94d5676ceae535580078b50001370ca0405480076955d56001e2d57559db3ab9
noncomputable def c2122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2122tll c2122tlr
noncomputable def c2122trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaaead9b9738a9aba6e5ce2a6a03b573aaba80ed5ce2a6ad9b9738002b66e48e000ae9b9238a9280003824d56001e31575580078c5000a0001238002c66e48e
noncomputable def c2122trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d5678cdd5d7559e337574d57374dd5d755cdd3757015278cdd5c0001db37170001374dc5ca9a80f15ce2a6b19b973aabac66e5ceaaea03c5738054cdd3757
noncomputable def c2122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936342504910) c2122trl c2122trr
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603530865337) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xf19cdd33b6603c63373a6e6cdc03b40038000), (unpackWindows 7 3 5 0x155d4a9aaeab4d5602a40028000), c2122t⟩
theorem c2122tll_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tll.values = true := by
  decide +kernel
theorem c2122tlr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tlr.values = true := by
  decide +kernel
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2122tll c2122tlr (by decide +kernel) c2122tll_closed c2122tlr_closed
theorem c2122trl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trl.values = true := by
  decide +kernel
theorem c2122trr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trr.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936342504910) c2122trl c2122trr (by decide +kernel) c2122trl_closed c2122trr_closed
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603530865337) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 9001253597
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd03cc400f103fc43ffc000c00ff00cff0f031
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0c0f833fe0fff833f203ff4fffdfc0c83ff2
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 10281253597
noncomputable def c2124tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4fffcffff0f0310cff0f3fc000c0f0fcfc3f3f3fc
noncomputable def c2124tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff7f03d3c3f7f0fd0ffc4fff10cfc4f3f1fcfc7fff1
noncomputable def c2124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2124tll c2124tlr
noncomputable def c2124trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cffbff3e3c3fbf0fe03cf83f3efc0c80f320c0f8ff3e
noncomputable def c2124trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf03f3c3fcf3ff3cf3cf3fffbfffe0cf3ff3cf
noncomputable def c2124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c2124trl c2124trr
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2124t⟩
theorem c2124tll_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tll.values = true := by
  decide +kernel
theorem c2124tlr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tlr.values = true := by
  decide +kernel
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2124tll c2124tlr (by decide +kernel) c2124tll_closed c2124tlr_closed
theorem c2124trl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trl.values = true := by
  decide +kernel
theorem c2124trr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trr.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c2124trl c2124trr (by decide +kernel) c2124trl_closed c2124trr_closed
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 14121253597
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffff0320c0f800f1000c033fc3c0c4f0fd
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 16681253597
noncomputable def c2126t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffffc0c8303e0cff800f1000c033fc3c0c4f0fd
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2126t⟩
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126t.values = true := by
  decide +kernel
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 20521253597
noncomputable def c2127t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0cff83ffefc0c8f3fd3fff4303e03fc4f031003c433fc000c00ff00fff0f0fd
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2127t⟩
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127t.values = true := by
  decide +kernel
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 21801253597
noncomputable def c2128t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff80fff0c0f8fffdfc0c833fe3c3f400f103fc43ffc000c033fc3c0c4f3fd
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2128t⟩
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128t.values = true := by
  decide +kernel
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 23081253597
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0cff83ffe03fc8fffdfc0c8303e3c3f400f103fc43ffc000c033fc3c0c4f3fd
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 1321277237
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf30fbcfdf0c83cfc3c7c3103c40cc00c000cc330cfd
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 1321277277
noncomputable def c2131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef0c803e0f3ccfd03c70f130c403003330ccf0c7cfd
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2131t⟩
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  decide +kernel
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 1321277297
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf003fc3230f83cf33f40f1c3c70cc00c00ccf0c7cfd
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 1321277437
noncomputable def c2133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef3f7c320f3f0f1f0c40f103f0030f0c0c3cc3f0cfd
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2133t⟩
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  decide +kernel
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 1321277457
noncomputable def c2134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c40f1c3c70fc00c003c03f0c31
noncomputable def c2134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff3f7c3230fb0cf
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2134t⟩
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tl.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tr.values = true := by
  decide +kernel
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 1321277477
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3fc3230fb3cf33f40f1c3c70fc00c00fcf0c7cfd
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 1321277497
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c70fc00c303003f3c31
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc3ef3f7c3230f8c0f
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 1321277557
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c3df3c43f13fc7c3103c40fc00c303cc3f0cf1
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cff0f8cfef3f7c3230fbcfe
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 3881277217
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3230f4cfdf3f40f100c0c31f0c70f1
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f80fec3fb0cf
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 5225277217
noncomputable def c2139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cf003c0cf0f3cc3ef3f7c32c3c4030f0c40f133f4003
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2139t⟩
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  decide +kernel
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 5545277217
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcf133f7cfd03c70f100c3030f0c4cf1
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff0f8003003f0cf
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 6185277217
noncomputable def c2141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f7c32f0f4ff1ffc4cfd0fc40f1c3c70f000c00f0f0c73f1
noncomputable def c2141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c03333fbcfe003f0cf
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2141t⟩
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  decide +kernel
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 7721277237
noncomputable def c2142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ccfc030c3c330f000c033003c03f0
noncomputable def c2142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf43f1fcc40f1f3c4ff1
noncomputable def c2142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2142tll c2142tlr
noncomputable def c2142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbf323ff7ffdf0cbcf2
noncomputable def c2142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe33fbcfe3ff8ccf
noncomputable def c2142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2142trl c2142trr
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2142t⟩
theorem c2142tll_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tll.values = true := by
  decide +kernel
theorem c2142tlr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tlr.values = true := by
  decide +kernel
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2142tll c2142tlr (by decide +kernel) c2142tll_closed c2142tlr_closed
theorem c2142trl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142trl.values = true := by
  decide +kernel
theorem c2142trr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142trr.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2142trl c2142trr (by decide +kernel) c2142trl_closed c2142trr_closed
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 7721277257
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0cf3c303e3c3f7f0320c3f800f100fc40f0c000c0030c3c0c4f03d
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 7721277277
noncomputable def c2144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4f0c00c03300c33f0c
noncomputable def c2144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f4ffdfff7f3d3fc7ff1f0f4cfd
noncomputable def c2144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2144tll c2144tlr
noncomputable def c2144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0f83f203cb0f2f3cb3f2
noncomputable def c2144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe33fbcfe3ff8ccf
noncomputable def c2144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2144trl c2144trr
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2144t⟩
theorem c2144tll_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tll.values = true := by
  decide +kernel
theorem c2144tlr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tlr.values = true := by
  decide +kernel
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2144tll c2144tlr (by decide +kernel) c2144tll_closed c2144tlr_closed
theorem c2144trl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144trl.values = true := by
  decide +kernel
theorem c2144trr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144trr.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2144trl c2144trr (by decide +kernel) c2144trl_closed c2144trr_closed
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 7721277337
noncomputable def c2145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030c3c30c0c00c03300033c0c
noncomputable def c2145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7f3d33f7ff1fcc40f1f3c7c3d
noncomputable def c2145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2145tll c2145tlr
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff3fbffef33cf3e30fbc3ef3cbffdf0cbf32ffcbf3e
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2145t⟩
theorem c2145tll_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tll.values = true := by
  decide +kernel
theorem c2145tlr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tlr.values = true := by
  decide +kernel
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2145tll c2145tlr (by decide +kernel) c2145tll_closed c2145tlr_closed
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 7721277377
noncomputable def c2146tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c4f0c00c03300c33f0c
noncomputable def c2146tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7c3d03c7cf1ffc7f3d
noncomputable def c2146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2146tll c2146tlr
noncomputable def c2146trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30fbcf200cbc32fccbff2
noncomputable def c2146trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccffcfbcfefffbccf
noncomputable def c2146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2146trl c2146trr
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2146t⟩
theorem c2146tll_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tll.values = true := by
  decide +kernel
theorem c2146tlr_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tlr.values = true := by
  decide +kernel
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2146tll c2146tlr (by decide +kernel) c2146tll_closed c2146tlr_closed
theorem c2146trl_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146trl.values = true := by
  decide +kernel
theorem c2146trr_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146trr.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2146trl c2146trr (by decide +kernel) c2146trl_closed c2146trr_closed
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 7721277457
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7f3d33f7ff1f3c4ff1f0f40f1f0c7f313cf00300cc033cfcf0cf1
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff3fbffef33cf3e30fbc3ef3cbffdf0cbf32ffcbf3e
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 7721277537
noncomputable def c2148tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3f3c03f0cfc0fc033c00c033003c0f3c
noncomputable def c2148tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf43f1ffc7c3dfcc40f13ff3ffcf0c7cf1
noncomputable def c2148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2148tll c2148tlr
noncomputable def c2148trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f3f4ffdfff7cf2
noncomputable def c2148trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe33fbcfe3ff8ccf
noncomputable def c2148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2148trl c2148trr
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2148t⟩
theorem c2148tll_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tll.values = true := by
  decide +kernel
theorem c2148tlr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tlr.values = true := by
  decide +kernel
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2148tll c2148tlr (by decide +kernel) c2148tll_closed c2148tlr_closed
theorem c2148trl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148trl.values = true := by
  decide +kernel
theorem c2148trr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148trr.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2148trl c2148trr (by decide +kernel) c2148trl_closed c2148trr_closed
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 7721277557
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb7d3f2d53dae97a5bd6f6a0002e74000474f2810152001e254002af4fca50000000ca0405682fa7f401520000a040001e3a794000000006000003f321800153a5e9fd00006643281
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a7b7d2f55cade8017d57000a03c749ca9edf4fae60001a7e645ca9eaf4bd572b7a001eb18002bf3248e000a78e9af8a9280003820153a7e7b2405680f1ee9000a0001238a9eaf4fae6
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1364326327741) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x2fa3c75a5eb4fc80177e6403c6fa7af4fbe96bd2c0038000), (unpackWindows 6 3 5 0xade953d015a02a40028000), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1364326327741) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 7721277577
noncomputable def c2150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4f3c00c03300cf3f3c
noncomputable def c2150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff4f3dffc4c3df0f7f3d
noncomputable def c2150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2150tll c2150tlr
noncomputable def c2150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef0f8f3efcfbff2fcc80f2f3c8c3e
noncomputable def c2150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cff3f8ffefff8ccf
noncomputable def c2150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2150trl c2150trr
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2150t⟩
theorem c2150tll_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tll.values = true := by
  decide +kernel
theorem c2150tlr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tlr.values = true := by
  decide +kernel
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2150tll c2150tlr (by decide +kernel) c2150tll_closed c2150tlr_closed
theorem c2150trl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150trl.values = true := by
  decide +kernel
theorem c2150trr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150trr.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2150trl c2150trr (by decide +kernel) c2150trl_closed c2150trr_closed
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 9385277217
noncomputable def c2151tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c7cf1ffc433100c0330f0c7f31
noncomputable def c2151tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff7cfd3cf7f3d33f43fd
noncomputable def c2151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2151tll c2151tlr
noncomputable def c2151trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfef0f8f3efcfbff233cbcf23fc8c3e
noncomputable def c2151trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf030c3c3033fccf
noncomputable def c2151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2151trl c2151trr
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2151t⟩
theorem c2151tll_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tll.values = true := by
  decide +kernel
theorem c2151tlr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tlr.values = true := by
  decide +kernel
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2151tll c2151tlr (by decide +kernel) c2151tll_closed c2151tlr_closed
theorem c2151trl_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151trl.values = true := by
  decide +kernel
theorem c2151trr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151trr.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2151trl c2151trr (by decide +kernel) c2151trl_closed c2151trr_closed
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 10025277217
noncomputable def c2152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cf10fc7ff10cc7f3100c03f0f0c40f1
noncomputable def c2152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323ff7ffdf0cbcfd3cf7f3d33f43fd
noncomputable def c2152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2152tll c2152tlr
noncomputable def c2152trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe3cfbf3e33f8c3ef3c8ff2ffcbc3e
noncomputable def c2152trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80f30fccccf
noncomputable def c2152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2152trl c2152trr
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2152t⟩
theorem c2152tll_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tll.values = true := by
  decide +kernel
theorem c2152tlr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tlr.values = true := by
  decide +kernel
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2152tll c2152tlr (by decide +kernel) c2152tll_closed c2152tlr_closed
theorem c2152trl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152trl.values = true := by
  decide +kernel
theorem c2152trr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152trr.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2152trl c2152trr (by decide +kernel) c2152trl_closed c2152trr_closed
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 10281277217
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c323ff7ffd33f7c3dfcf7cfd3fc4cf1f3c7f3100c3c3103c7ff1
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fcfefffbccf3cfbc3e0cfbff2fccbcf230fbf3e
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 11625277217
noncomputable def c2154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f10fc3c3100c033003c3f31
noncomputable def c2154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f0cbf32f3c8ffdfcf4cfdf3f7ffd
noncomputable def c2154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2154tll c2154tlr
noncomputable def c2154trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffe000c30333fbcfef0f8f3efcf8ffe
noncomputable def c2154trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0ff03c30f3c3cccf
noncomputable def c2154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2154trl c2154trr
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2154t⟩
theorem c2154tll_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tll.values = true := by
  decide +kernel
theorem c2154tlr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tlr.values = true := by
  decide +kernel
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2154tll c2154tlr (by decide +kernel) c2154tll_closed c2154tlr_closed
theorem c2154trl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154trl.values = true := by
  decide +kernel
theorem c2154trr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154trr.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2154trl c2154trr (by decide +kernel) c2154trl_closed c2154trr_closed
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 11945277217
noncomputable def c2155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f100c3c31fcc7cf1
noncomputable def c2155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc32f3f4ffdfff7f32
noncomputable def c2155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2155tll c2155tlr
noncomputable def c2155trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c303003fffe3cfbf3ef3f8003
noncomputable def c2155trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf0c3cf0ffc3fccf
noncomputable def c2155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2155trl c2155trr
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2155t⟩
theorem c2155tll_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tll.values = true := by
  decide +kernel
theorem c2155tlr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tlr.values = true := by
  decide +kernel
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2155tll c2155tlr (by decide +kernel) c2155tll_closed c2155tlr_closed
theorem c2155trl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155trl.values = true := by
  decide +kernel
theorem c2155trr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155trr.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2155trl c2155trr (by decide +kernel) c2155trl_closed c2155trr_closed
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 12585277217
noncomputable def c2156tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c43f1ffc7f3100c00f0f0c40f1
noncomputable def c2156tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffcbffd33f7cfd3ff7c32
noncomputable def c2156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2156tll c2156tlr
noncomputable def c2156trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff80330ccfcfe3cfbf3e33f8ffe
noncomputable def c2156trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0ff03c30f3c3cccf
noncomputable def c2156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2156trl c2156trr
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2156t⟩
theorem c2156tll_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tll.values = true := by
  decide +kernel
theorem c2156tlr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tlr.values = true := by
  decide +kernel
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2156tll c2156tlr (by decide +kernel) c2156tll_closed c2156tlr_closed
theorem c2156trl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156trl.values = true := by
  decide +kernel
theorem c2156trr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156trr.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2156trl c2156trr (by decide +kernel) c2156trl_closed c2156trr_closed
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 14121277237
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfff30fbcfdf0c83ffc3c7c3103c4ccc00c300cf330cfd
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 14121277277
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffcc3ef0cb03e0ffccfd03c70f130c40303333cccf0c7cfd
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 14121277337
noncomputable def c2159tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c00c000c303030c
noncomputable def c2159tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1ff33c31fcc7cf1
noncomputable def c2159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2159tll c2159tlr
noncomputable def c2159trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbc32f3f4ffdfff7f32
noncomputable def c2159trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffcfbcfefffbcff
noncomputable def c2159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2159trl c2159trr
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2159t⟩
theorem c2159tll_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tll.values = true := by
  decide +kernel
theorem c2159tlr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tlr.values = true := by
  decide +kernel
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2159tll c2159tlr (by decide +kernel) c2159tll_closed c2159tlr_closed
theorem c2159trl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159trl.values = true := by
  decide +kernel
theorem c2159trr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159trr.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2159trl c2159trr (by decide +kernel) c2159trl_closed c2159trr_closed
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 14121277377
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f7c3100c0cccf3300f1
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3e30fbc3e0cfbf3e
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 14121277437
noncomputable def c2161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fbcfdf0c83ff03c7cfcf0c7c3c00c3c3033f0cfd
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2161t⟩
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  decide +kernel
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 14121277457
noncomputable def c2162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0c8c3ef3fccfd03c7c3df3f0030f0f0cfcf0c7cfd
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2162t⟩
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  decide +kernel
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 14121277477
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef0c8c3e0ffc0f133f7cfc00c0cfcf0c7cfd
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 14121277497
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffc3230f83ff33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 14121277537
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7c3dfff3c3103c7cfc0ff3c3c00c03f033f0ffc
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30f8cfef3f7ffdf0c8ffe
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 14121277577
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3ff8c3e0ffbffef3f40f133f7cfc00c0cfcf0c7c32
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
