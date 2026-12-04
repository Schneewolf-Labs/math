import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c3033M : Machine 4 := unpackMachine4 18035847577
noncomputable def c3033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f080f133c7cf10ff0ffc00c30300fc3ffc
noncomputable def c3033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3ffbffef00c0ff
noncomputable def c3033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3033tl c3033tr
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3033t⟩
theorem c3033tl_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033tl.values = true := by
  decide +kernel
theorem c3033tr_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033tr.values = true := by
  decide +kernel
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3033tl c3033tr (by decide +kernel) c3033tl_closed c3033tr_closed
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 18035847597
noncomputable def c3034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43c203c4cf1f3c43fc3ff03f000c303003f3ffc
noncomputable def c3034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc033ffbffe0f0c0ff
noncomputable def c3034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3034tl c3034tr
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3034t⟩
theorem c3034tl_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tl.values = true := by
  decide +kernel
theorem c3034tr_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tr.values = true := by
  decide +kernel
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3034tl c3034tr (by decide +kernel) c3034tl_closed c3034tr_closed
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 18039063217
noncomputable def c3035tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c303000c4cf1
noncomputable def c3035tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23f37fcd03083cd00340cdc3373cd
noncomputable def c3035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3035tll c3035tlr
noncomputable def c3035trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffe300fc030ffb3fecf08fc2ff08ffe
noncomputable def c3035trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c3035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3035trl c3035trr
noncomputable def c3035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3035tl c3035tr
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3035t⟩
theorem c3035tll_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tll.values = true := by
  decide +kernel
theorem c3035tlr_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tlr.values = true := by
  decide +kernel
theorem c3035tl_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3035tll c3035tlr (by decide +kernel) c3035tll_closed c3035tlr_closed
theorem c3035trl_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035trl.values = true := by
  decide +kernel
theorem c3035trr_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035trr.values = true := by
  decide +kernel
theorem c3035tr_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3035trl c3035trr (by decide +kernel) c3035trl_closed c3035trr_closed
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3035tl c3035tr (by decide +kernel) c3035tl_closed c3035tr_closed
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 18039071217
noncomputable def c3036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c203f8fcdffc43cdff37cf10fc40f100c303033c4ff1
noncomputable def c3036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc0330fcffe0ffb3fefffbc3f
noncomputable def c3036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3036tl c3036tr
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3036t⟩
theorem c3036tl_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tl.values = true := by
  decide +kernel
theorem c3036tr_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tr.values = true := by
  decide +kernel
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3036tl c3036tr (by decide +kernel) c3036tl_closed c3036tr_closed
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 18039079217
noncomputable def c3037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0bfcd0f0b3cdffc43cd3f373f1f3c43f1c3c4030c0c00f133c4ff1
noncomputable def c3037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3ff00cc3f3ffbfc20ffb3fefff80ff
noncomputable def c3037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3037tl c3037tr
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3037t⟩
theorem c3037tl_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tl.values = true := by
  decide +kernel
theorem c3037tr_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tr.values = true := by
  decide +kernel
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3037tl c3037tr (by decide +kernel) c3037tl_closed c3037tr_closed
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 18039143217
noncomputable def c3038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff43c20ff4cfdf3f4ffd0fc4cf1f3c7c3100c303003c7c3d
noncomputable def c3038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc0330fcffef3f83fefffbc3f
noncomputable def c3038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3038tl c3038tr
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3038t⟩
theorem c3038tl_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tl.values = true := by
  decide +kernel
theorem c3038tr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tr.values = true := by
  decide +kernel
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3038tl c3038tr (by decide +kernel) c3038tl_closed c3038tr_closed
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 18039151217
noncomputable def c3039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfe3ff7ffd0f0bcf10fc40f100c303033c43fd
noncomputable def c3039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3ffbffef00c0ff
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3039t⟩
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tl.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tr.values = true := by
  decide +kernel
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 18039159217
noncomputable def c3040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c20ff83fd3ff7ffd33c7cf100c303003c43f1
noncomputable def c3040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffffbc0330fccff
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3040t⟩
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tl.values = true := by
  decide +kernel
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tr.values = true := by
  decide +kernel
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 18039183217
noncomputable def c3041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c20ff83fd3ff7ffd33c7cf100c303003c43f1
noncomputable def c3041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffffbc0330fccff
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3041t⟩
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tl.values = true := by
  decide +kernel
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tr.values = true := by
  decide +kernel
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 18039191217
noncomputable def c3042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c20ff83fd3ff7ffd33c7cf100c303003c43f1
noncomputable def c3042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffffbc0330fccff
noncomputable def c3042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3042tl c3042tr
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3042t⟩
theorem c3042tl_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tl.values = true := by
  decide +kernel
theorem c3042tr_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tr.values = true := by
  decide +kernel
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3042tl c3042tr (by decide +kernel) c3042tl_closed c3042tr_closed
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 18042247217
noncomputable def c3043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe0f083fe3ff8cf100c303003c7cf1
noncomputable def c3043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c3043tl c3043tr
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3043t⟩
theorem c3043tl_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tl.values = true := by
  decide +kernel
theorem c3043tr_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tr.values = true := by
  decide +kernel
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c3043tl c3043tr (by decide +kernel) c3043tl_closed c3043tr_closed
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 18045447217
noncomputable def c3044tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf003fc00c33fe3cffbf3fe3c3c7f0f1000c3c030003c403c2
noncomputable def c3044tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc00ff3c3fcf3ff
noncomputable def c3044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c3044tl c3044tr
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3044t⟩
theorem c3044tl_closed : every (GhostNGram.checkLocal c3044M c3044S 2) c3044tl.values = true := by
  decide +kernel
theorem c3044tr_closed : every (GhostNGram.checkLocal c3044M c3044S 2) c3044tr.values = true := by
  decide +kernel
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 2) c3044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c3044tl c3044tr (by decide +kernel) c3044tl_closed c3044tr_closed
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 18048647217
noncomputable def c3045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ffc03ff08c03c0ff3c2f3083c2c3c4030c0c40f13308fc2
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3045t⟩
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  decide +kernel
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 18112647217
noncomputable def c3046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff00ffc2000cc3fcf0b0020f0b0f100c00f10008fc2
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3046t⟩
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  decide +kernel
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 18314247237
noncomputable def c3047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff000c0ce0f3bc030f08cf10008c0c00c303003c400e
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3047t⟩
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  decide +kernel
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 18323847237
noncomputable def c3048tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc3c03f0cfc333000c30300cc00f0
noncomputable def c3048tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc7cf10fc40f10c30f0cfc30cf1
noncomputable def c3048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c3048tll c3048tlr
noncomputable def c3048trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc0fcc3ff0ffce0f083ce3f3bc03
noncomputable def c3048trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3048trl c3048trr
noncomputable def c3048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3048tl c3048tr
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3048t⟩
theorem c3048tll_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tll.values = true := by
  decide +kernel
theorem c3048tlr_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tlr.values = true := by
  decide +kernel
theorem c3048tl_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c3048tll c3048tlr (by decide +kernel) c3048tll_closed c3048tlr_closed
theorem c3048trl_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048trl.values = true := by
  decide +kernel
theorem c3048trr_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048trr.values = true := by
  decide +kernel
theorem c3048tr_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3048trl c3048trr (by decide +kernel) c3048trl_closed c3048trr_closed
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3048tl c3048tr (by decide +kernel) c3048tl_closed c3048tr_closed
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 18330247237
noncomputable def c3049tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c03c4c0cf030f0cccc30f000c30300cc33f0
noncomputable def c3049tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800e303bc0e0008302f3c4ff1ffc43c2
noncomputable def c3049tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3049tll c3049tlr
noncomputable def c3049trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc30f0c303fc0c0c3ff38003fc383ce3f3bc03
noncomputable def c3049trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff30ffc3f3cfccff
noncomputable def c3049tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c3049trl c3049trr
noncomputable def c3049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3049tl c3049tr
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3049t⟩
theorem c3049tll_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tll.values = true := by
  decide +kernel
theorem c3049tlr_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tlr.values = true := by
  decide +kernel
theorem c3049tl_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3049tll c3049tlr (by decide +kernel) c3049tll_closed c3049tlr_closed
theorem c3049trl_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049trl.values = true := by
  decide +kernel
theorem c3049trr_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049trr.values = true := by
  decide +kernel
theorem c3049tr_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c3049trl c3049trr (by decide +kernel) c3049trl_closed c3049trr_closed
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3049tl c3049tr (by decide +kernel) c3049tl_closed c3049tr_closed
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 18333447237
noncomputable def c3050tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333f03033c0c03c30f000c3030ccc03f0
noncomputable def c3050tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3fc7ff10f0bcf1fc300f133c43f1
noncomputable def c3050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c3050tll c3050tlr
noncomputable def c3050trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff30cfc3ff0ff03ff3bc030c0ccc3
noncomputable def c3050trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c3050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3050trl c3050trr
noncomputable def c3050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3050tl c3050tr
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3050t⟩
theorem c3050tll_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tll.values = true := by
  decide +kernel
theorem c3050tlr_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tlr.values = true := by
  decide +kernel
theorem c3050tl_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c3050tll c3050tlr (by decide +kernel) c3050tll_closed c3050tlr_closed
theorem c3050trl_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050trl.values = true := by
  decide +kernel
theorem c3050trr_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050trr.values = true := by
  decide +kernel
theorem c3050tr_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3050trl c3050trr (by decide +kernel) c3050trl_closed c3050trr_closed
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3050tl c3050tr (by decide +kernel) c3050tl_closed c3050tr_closed
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 18355847237
noncomputable def c3051tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x54d79801d3e15d00019534074f85e6c79841500000878d1535b54000021e3454d79800001d48f1841578000001d2035b55e0000007480000000074f857180000000000000c01e6122800000030000655e0000007480000654000021e34
noncomputable def c3051tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x54d6d500001d3de400000000031460241535e74f8573d84000654000074f7979841500001d3de4000001d3e15c50135e6120000033ca5054d78001d3d88435e61200000029d0654d78001d3d8840000000000031404654d79d3e15cf61
noncomputable def c3051tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 955136132284702316) c3051tll c3051tlr
noncomputable def c3051trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x195000000343de61054000000d0f00654d000000200d84153400000080335b54d000000200d054d6c001d3e15600654d3e15cf41e8d79840001d3e15654d7980000cf4128000018001d3e15619535b00074f8558d41534f8573d07a
noncomputable def c3051trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x19534001d3db8735054d00074f6e1c000654074f84d5f54d41501d3e1357d535b54000000d7741535074f85754fc654d6c00007553f00000674f857545cd7984000000d53f19535074f85754fd054d6c00007553f
noncomputable def c3051tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1649267496215) c3051trl c3051trr
noncomputable def c3051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 66663302658) c3051tl c3051tr
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 6 0x1d3e100001d74f85700074f000003000000), (unpackWindows 17 4 6 0x41535e19535e41535b19535b54d79854d6d579841554d41500019535e61235e61041535019535035054d00654d000006000000), c3051t⟩
theorem c3051tll_closed : every (GhostNGram.checkLocal c3051M c3051S 3) c3051tll.values = true := by
  decide +kernel
theorem c3051tlr_closed : every (GhostNGram.checkLocal c3051M c3051S 3) c3051tlr.values = true := by
  decide +kernel
theorem c3051tl_closed : every (GhostNGram.checkLocal c3051M c3051S 3) c3051tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 955136132284702316) c3051tll c3051tlr (by decide +kernel) c3051tll_closed c3051tlr_closed
theorem c3051trl_closed : every (GhostNGram.checkLocal c3051M c3051S 3) c3051trl.values = true := by
  decide +kernel
theorem c3051trr_closed : every (GhostNGram.checkLocal c3051M c3051S 3) c3051trr.values = true := by
  decide +kernel
theorem c3051tr_closed : every (GhostNGram.checkLocal c3051M c3051S 3) c3051tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1649267496215) c3051trl c3051trr (by decide +kernel) c3051trl_closed c3051trr_closed
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 3) c3051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 66663302658) c3051tl c3051tr (by decide +kernel) c3051tl_closed c3051tr_closed
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 18365447237
noncomputable def c3052tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0333f0303333000c30300cc30f0
noncomputable def c3052tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffbff10f0bcf1fc300f133c4ff1
noncomputable def c3052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c3052tll c3052tlr
noncomputable def c3052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fff0cc3ff30fffef00ff030f0cf3f
noncomputable def c3052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3052tl c3052tr
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3052t⟩
theorem c3052tll_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tll.values = true := by
  decide +kernel
theorem c3052tlr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tlr.values = true := by
  decide +kernel
theorem c3052tl_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c3052tll c3052tlr (by decide +kernel) c3052tll_closed c3052tlr_closed
theorem c3052tr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tr.values = true := by
  decide +kernel
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3052tl c3052tr (by decide +kernel) c3052tl_closed c3052tr_closed
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 18307847277
noncomputable def c3053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3c4cf1c0080cc00c303030300f1
noncomputable def c3053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03ff3ce3f0800e0f38003
noncomputable def c3053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3053tl c3053tr
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3053t⟩
theorem c3053tl_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053tl.values = true := by
  decide +kernel
theorem c3053tr_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053tr.values = true := by
  decide +kernel
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3053tl c3053tr (by decide +kernel) c3053tl_closed c3053tr_closed
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 18314247277
noncomputable def c3054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08002c0083c203c70f100c30303030cf1
noncomputable def c3054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03ff3ce00380ce0f38003
noncomputable def c3054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3054tl c3054tr
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3054t⟩
theorem c3054tl_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054tl.values = true := by
  decide +kernel
theorem c3054tr_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054tr.values = true := by
  decide +kernel
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3054tl c3054tr (by decide +kernel) c3054tl_closed c3054tr_closed
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 18317447277
noncomputable def c3055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cf1c0080f100c303030330f1
noncomputable def c3055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fc0033f083cecf3bc03
noncomputable def c3055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3055tl c3055tr
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3055t⟩
theorem c3055tl_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tl.values = true := by
  decide +kernel
theorem c3055tr_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tr.values = true := by
  decide +kernel
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3055tl c3055tr (by decide +kernel) c3055tl_closed c3055tr_closed
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 18323847277
noncomputable def c3056tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3f116ea340cfc00088d0a3f00022340cfc45ba8d0019f16cb0b3147c5b2c2c0000000060000045ba898019e00230b31478016c2c
noncomputable def c3056tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7e2888b74f80006a2530233f00002888003222dd3e019edd45b87147b7516e10000dd44a0406781116e1c51e0445b840000065302
noncomputable def c3056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3056tll c3056tlr
noncomputable def c3056trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc000de5ccf580004037e28000100c067800058f33f1a8b692a8fc6a2da4a7e29a8b74f8cfc222da4aa3f088b692a8fc0000a5a
noncomputable def c3056trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3d7a8b65accf5a22d96ba3d688b65accf5ea2d96bc51e002171c067c5ba5c7a3d60002c8df8a01117b77e28dd45edf147c5ba5c7
noncomputable def c3056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 863311767) c3056trl c3056trr
noncomputable def c3056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 916643134) c3056tl c3056tr
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b74dd44088ea2d445a00200018000), (unpackWindows 7 3 5 0x147e0cfc3f14c51e033c0030000), c3056t⟩
theorem c3056tll_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056tll.values = true := by
  decide +kernel
theorem c3056tlr_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056tlr.values = true := by
  decide +kernel
theorem c3056tl_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3056tll c3056tlr (by decide +kernel) c3056tll_closed c3056tlr_closed
theorem c3056trl_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056trl.values = true := by
  decide +kernel
theorem c3056trr_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056trr.values = true := by
  decide +kernel
theorem c3056tr_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 863311767) c3056trl c3056trr (by decide +kernel) c3056trl_closed c3056trr_closed
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 2) c3056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 916643134) c3056tl c3056tr (by decide +kernel) c3056tl_closed c3056tr_closed
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 18327047277
noncomputable def c3057tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000800f10c3c40f0c000c0c0300c0300f31
noncomputable def c3057tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc303f03cfcf00300f0803cec000c33c3
noncomputable def c3057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c3057tl c3057tr
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c3057t⟩
theorem c3057tl_closed : every (GhostNGram.checkLocal c3057M c3057S 2) c3057tl.values = true := by
  decide +kernel
theorem c3057tr_closed : every (GhostNGram.checkLocal c3057M c3057S 2) c3057tr.values = true := by
  decide +kernel
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 2) c3057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c3057tl c3057tr (by decide +kernel) c3057tl_closed c3057tr_closed
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 18330247277
noncomputable def c3058tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040003691281b3f516d2320cfd00088d8b3f40022363567c5b8d2c000116d23235678018d2c000000006000678008d2c019f16e34b0cfd45b48c8
noncomputable def c3058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ead48b78f8cfd45bc95a000c88b78f9fab222de3e000d48b78f80005225302000116f246b567b6916e9d59e0445ba4067b6916e900000194c08cfd0000b22
noncomputable def c3058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27784189673) c3058tll c3058tlr
noncomputable def c3058trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb3d6000308dfab01117b7019e000163c0030003797000cda45e5ecfd522db6233d6000100ecfd222db62b3f40002d88cfd222db6233f548b6d89fab0000403
noncomputable def c3058trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9522da737ea548b69cecf5d22dc53002488b69cdfa9222da7333d688b714ecf5a22dc53d59e002171c067c5b45c7d59f16d171ccf5d22dc53
noncomputable def c3058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2176263460791) c3058trl c3058trr
noncomputable def c3058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3091644270938) c3058tl c3058tr
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b68da44088d22d445a00200018000), (unpackWindows 7 3 5 0x167e8cfd3f56d59e033c0030000), c3058t⟩
theorem c3058tll_closed : every (GhostNGram.checkLocal c3058M c3058S 2) c3058tll.values = true := by
  decide +kernel
theorem c3058tlr_closed : every (GhostNGram.checkLocal c3058M c3058S 2) c3058tlr.values = true := by
  decide +kernel
theorem c3058tl_closed : every (GhostNGram.checkLocal c3058M c3058S 2) c3058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27784189673) c3058tll c3058tlr (by decide +kernel) c3058tll_closed c3058tlr_closed
theorem c3058trl_closed : every (GhostNGram.checkLocal c3058M c3058S 2) c3058trl.values = true := by
  decide +kernel
theorem c3058trr_closed : every (GhostNGram.checkLocal c3058M c3058S 2) c3058trr.values = true := by
  decide +kernel
theorem c3058tr_closed : every (GhostNGram.checkLocal c3058M c3058S 2) c3058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2176263460791) c3058trl c3058trr (by decide +kernel) c3058trl_closed c3058trr_closed
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 2) c3058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3091644270938) c3058tl c3058tr (by decide +kernel) c3058tl_closed c3058tr_closed
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 18333447277
noncomputable def c3059tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x486530233f40002c88067b6916e90001c90ca0406781116e900000194c08cfd00088d833f516d23600678008d2c000000006000003792180019ede634b00000003281
noncomputable def c3059tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7eac88b69cdfab522da73000dc90de5c00045bc91b33d716f312c067800058f019ede4963ccf58000403000d48b78f8cfd45bcb627eac000100c0030003797
noncomputable def c3059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 841145918) c3059tl c3059tr
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x116f22da37926d220446916a22d0011c90c0018000), (unpackWindows 4 3 5 0x33f4033c0030000), c3059t⟩
theorem c3059tl_closed : every (GhostNGram.checkLocal c3059M c3059S 2) c3059tl.values = true := by
  decide +kernel
theorem c3059tr_closed : every (GhostNGram.checkLocal c3059M c3059S 2) c3059tr.values = true := by
  decide +kernel
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 2) c3059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 841145918) c3059tl c3059tr (by decide +kernel) c3059tl_closed c3059tr_closed
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 18349447277
noncomputable def c3060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc2f3c70020f080f1c3c4c0c00c3030f030cf1
noncomputable def c3060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fc0ffc3fc003f00cffe0ffb3fefff8c3f
noncomputable def c3060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3060tl c3060tr
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3060t⟩
theorem c3060tl_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060tl.values = true := by
  decide +kernel
theorem c3060tr_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060tr.values = true := by
  decide +kernel
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3060tl c3060tr (by decide +kernel) c3060tl_closed c3060tr_closed
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 18362247277
noncomputable def c3061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff083fecf0b0020f08fc233c40f1c3c4c0c00c3030f033cf1
noncomputable def c3061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fc0033ffbffef00f0ff
noncomputable def c3061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3061tl c3061tr
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3061t⟩
theorem c3061tl_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tl.values = true := by
  decide +kernel
theorem c3061tr_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tr.values = true := by
  decide +kernel
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3061tl c3061tr (by decide +kernel) c3061tl_closed c3061tr_closed
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 18365447277
noncomputable def c3062tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7643281019e0445ba4cfd00088d8abf400223600000003281b55e00634b3f578018d2c0000000060000037b2180019e00234b0067b7b8d2c
noncomputable def c3062tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33f516f6d8adfaa22debeffea88b7afaafd0000b6233f40002c88003222debefd5e0445ba4000006530200012194c0b56aa22debe
noncomputable def c3062tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115865675497) c3062tll c3062tlr
noncomputable def c3062trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xffea0445edeaf58000c23d5aa0445ededfa81117b7000c000de5c00376437977eac000100c067800058f019edec963c00045bd91b
noncomputable def c3062trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfffe88b6bddfab222daf7d5be88b6bdedffa22daf7d5bf16f7f5edffc5bdfd7fd5e002171ccf5c5bdc4b7ead16f7f5ffffc5bdfd7
noncomputable def c3062tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115864589767) c3062trl c3062trr
noncomputable def c3062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890534626307) c3062tl c3062tr
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b7adec8088a22d0011d90c0018000), (unpackWindows 14 3 5 0x3fffdbffd5bf57e8cfd3f56ffeb6fd756afeafb55e033c0030000), c3062t⟩
theorem c3062tll_closed : every (GhostNGram.checkLocal c3062M c3062S 2) c3062tll.values = true := by
  decide +kernel
theorem c3062tlr_closed : every (GhostNGram.checkLocal c3062M c3062S 2) c3062tlr.values = true := by
  decide +kernel
theorem c3062tl_closed : every (GhostNGram.checkLocal c3062M c3062S 2) c3062tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115865675497) c3062tll c3062tlr (by decide +kernel) c3062tll_closed c3062tlr_closed
theorem c3062trl_closed : every (GhostNGram.checkLocal c3062M c3062S 2) c3062trl.values = true := by
  decide +kernel
theorem c3062trr_closed : every (GhostNGram.checkLocal c3062M c3062S 2) c3062trr.values = true := by
  decide +kernel
theorem c3062tr_closed : every (GhostNGram.checkLocal c3062M c3062S 2) c3062tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115864589767) c3062trl c3062trr (by decide +kernel) c3062trl_closed c3062trr_closed
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 2) c3062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890534626307) c3062tl c3062tr (by decide +kernel) c3062tl_closed c3062tr_closed
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 18304655297
noncomputable def c3063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff000f003f00c0f1033400c00c0c3030303c2
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3063t⟩
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063t.values = true := by
  decide +kernel
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 18304663297
noncomputable def c3064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f10034c0c00c0c300030031
noncomputable def c3064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f30fcc030f08003c00fc03
noncomputable def c3064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c3064tl c3064tr
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3064t⟩
theorem c3064tl_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064tl.values = true := by
  decide +kernel
theorem c3064tr_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064tr.values = true := by
  decide +kernel
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c3064tl c3064tr (by decide +kernel) c3064tl_closed c3064tr_closed
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 18304679297
noncomputable def c3065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fff00f003300c03f0f080f1033400c00c0c303030003
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3065t⟩
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  decide +kernel
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 18304695297
noncomputable def c3066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c23c300f10334f3000c0c300cc0c0c
noncomputable def c3066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cff0c3f00f303fc0fcc3
noncomputable def c3066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c3066tl c3066tr
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3066t⟩
theorem c3066tl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tl.values = true := by
  decide +kernel
theorem c3066tr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tr.values = true := by
  decide +kernel
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c3066tl c3066tr (by decide +kernel) c3066tl_closed c3066tr_closed
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 18304703297
noncomputable def c3067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30030f08003033433103c40c20c3000c303033000c0c303cc0f0c
noncomputable def c3067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff30ffcc300fc33fc30ff03030f303f00c3033c0ccc3
noncomputable def c3067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c3067tl c3067tr
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3067t⟩
theorem c3067tl_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tl.values = true := by
  decide +kernel
theorem c3067tr_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tr.values = true := by
  decide +kernel
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c3067tl c3067tr (by decide +kernel) c3067tl_closed c3067tr_closed
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 18304711297
noncomputable def c3068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080f103343023cc0c0c00c0c300cc0f0c
noncomputable def c3068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30cc3f3cfc0c3f00f303fc0f0c3
noncomputable def c3068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c3068tl c3068tr
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3068t⟩
theorem c3068tl_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068tl.values = true := by
  decide +kernel
theorem c3068tr_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068tr.values = true := by
  decide +kernel
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c3068tl c3068tr (by decide +kernel) c3068tl_closed c3068tr_closed
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 18304719297
noncomputable def c3069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303c40cd0f08c0c00c0c303cc0f0c
noncomputable def c3069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cff0c30c0f303fc0fcc3
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3069t⟩
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tl.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tr.values = true := by
  decide +kernel
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 18304735297
noncomputable def c3070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff003f00cc3f03c40fd00c0c3030303c2
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3070t⟩
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070t.values = true := by
  decide +kernel
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 18304759297
noncomputable def c3071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff003f00cc3f03c40fd00c0c3030303c2
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3071t⟩
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071t.values = true := by
  decide +kernel
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 18304775297
noncomputable def c3072tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ae346e6cb1f688014b2c8da20052cb0067d1b9b2c019e0022cb1eb88014b2c0000000060000051b9998000196e66622b88014b2c
noncomputable def c3072tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ae20051b62368e5b9b2c019e0051b61eb880146d87ae396e6cb22b8e5b9b2c7da346e6cb2368d1b9b2c019f96e6cb1f68e5b9b2c
noncomputable def c3072tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386074245932) c3072tlll c3072tllr
noncomputable def c3072tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7da396e5b60067e5b96d87ae396e5b622b8e5b96d88ae346e5b61f68d1b96d88da20051b60067d1b96d87ae346e5b62368d1b96d8
noncomputable def c3072tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb46c0a37316d15828dcc533ec0a3731571b028dcc5000cdcb72f4cf5828dcc50000000ca040003733281000c0a372f5715828dcc5
noncomputable def c3072tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433339856600) c3072tlrl c3072tlrr
noncomputable def c3072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2158355367640) c3072tll c3072tlr
noncomputable def c3072trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc000de5c000666530233d6000100c067800058f5c6cdcb7316d1b372dcc55c56dcb7316d15b72dcc533ecdcb73140000065302
noncomputable def c3072trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ae396e56de2b8d1b95b77da346e56de368d1b95b77da200516de36880145b733ec000288deb880145b78ae200516ddeb8d1b95b7
noncomputable def c3072trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 863188887) c3072trll c3072trlr
noncomputable def c3072trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c560a3639d71b0000a53b46c000294ccf5828d8e7019f96e573d7158000a537da396e56de368e5b95b7019f46e573ed158000a53
noncomputable def c3072trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d1b372d8e7b456dcb639ccfb372d8e75c6cdcb639ccf5b72d8e733ec0a3639d71b028d8e7b46c0a3639d715b72d8e7
noncomputable def c3072trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3098150492391) c3072trrl c3072trrr
noncomputable def c3072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386095216055) c3072trl c3072trr
noncomputable def c3072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890592484549) c3072tl c3072tr
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcb7346e400a37336e5a0a340018000), (unpackWindows 13 3 5 0x5a365c6c67da368bed18ae2f5c4067da2b5c5667ac0030000), c3072t⟩
theorem c3072tlll_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tlll.values = true := by
  decide +kernel
theorem c3072tllr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tllr.values = true := by
  decide +kernel
theorem c3072tll_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386074245932) c3072tlll c3072tllr (by decide +kernel) c3072tlll_closed c3072tllr_closed
theorem c3072tlrl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tlrl.values = true := by
  decide +kernel
theorem c3072tlrr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tlrr.values = true := by
  decide +kernel
theorem c3072tlr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433339856600) c3072tlrl c3072tlrr (by decide +kernel) c3072tlrl_closed c3072tlrr_closed
theorem c3072tl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2158355367640) c3072tll c3072tlr (by decide +kernel) c3072tll_closed c3072tlr_closed
theorem c3072trll_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trll.values = true := by
  decide +kernel
theorem c3072trlr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trlr.values = true := by
  decide +kernel
theorem c3072trl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 863188887) c3072trll c3072trlr (by decide +kernel) c3072trll_closed c3072trlr_closed
theorem c3072trrl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trrl.values = true := by
  decide +kernel
theorem c3072trrr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trrr.values = true := by
  decide +kernel
theorem c3072trr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3098150492391) c3072trrl c3072trrr (by decide +kernel) c3072trrl_closed c3072trrr_closed
theorem c3072tr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386095216055) c3072trl c3072trr (by decide +kernel) c3072trl_closed c3072trr_closed
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890592484549) c3072tl c3072tr (by decide +kernel) c3072tl_closed c3072tr_closed
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 18304783297
noncomputable def c3073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03f4cfdf3f7c0c03c7c3000c0c3030303f1
noncomputable def c3073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f0f0b003f00c0ff
noncomputable def c3073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3073tl c3073tr
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3073t⟩
theorem c3073tl_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073tl.values = true := by
  decide +kernel
theorem c3073tr_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073tr.values = true := by
  decide +kernel
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3073tl c3073tr (by decide +kernel) c3073tl_closed c3073tr_closed
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 18304791297
noncomputable def c3074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff003f00cc3f03c40fd00c0c3030303c2
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3074t⟩
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  decide +kernel
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 18304799297
noncomputable def c3075tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf033f30303033000c0c30f0c0f30
noncomputable def c3075tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3c2c00ccfdfc300f103f7cfd
noncomputable def c3075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c3075tll c3075tlr
noncomputable def c3075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fff0cc3f0f0ff03c30fcc3cf0cf3f
noncomputable def c3075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c3075tl c3075tr
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3075t⟩
theorem c3075tll_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tll.values = true := by
  decide +kernel
theorem c3075tlr_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tlr.values = true := by
  decide +kernel
theorem c3075tl_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c3075tll c3075tlr (by decide +kernel) c3075tll_closed c3075tlr_closed
theorem c3075tr_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tr.values = true := by
  decide +kernel
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c3075tl c3075tr (by decide +kernel) c3075tl_closed c3075tr_closed
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 18304647337
noncomputable def c3076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0f100c000c30303c2
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3076t⟩
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076t.values = true := by
  decide +kernel
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 18304655357
noncomputable def c3077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc00d00c0c0c03c43c2
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3077t⟩
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077t.values = true := by
  decide +kernel
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 18304663357
noncomputable def c3078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030f08c0300fc0f10034c0c00c000c00c40c2
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3078t⟩
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078t.values = true := by
  decide +kernel
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 18304671357
noncomputable def c3079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc003f00cc3f003400200c0c0c03c43c2
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3079t⟩
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079t.values = true := by
  decide +kernel
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 18304679357
noncomputable def c3080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000fc0330fc00d00c0c0c03c43c2
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3080t⟩
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 1) c3080t.values = true := by
  decide +kernel
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 18304695357
noncomputable def c3081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc00d00c0c0c03c43c2
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3081t⟩
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081t.values = true := by
  decide +kernel
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 18304703357
noncomputable def c3082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030f08c0300fc0f10034c0c00c000c00c40c2
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3082t⟩
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082t.values = true := by
  decide +kernel
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 18304711357
noncomputable def c3083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc003f00cc3f003400200c0c0c03c43c2
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3083t⟩
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  decide +kernel
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 18304719357
noncomputable def c3084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000fc0330fc00d00c0c0c03c43c2
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3084t⟩
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  decide +kernel
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 18304735357
noncomputable def c3085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c2f00cc3f03c403d00c0c3030300fd
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3085t⟩
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  decide +kernel
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 18304759357
noncomputable def c3086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030f08c0300fc0f100f4c0c00c000c00c40c2
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3086t⟩
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  decide +kernel
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 18304775357
noncomputable def c3087tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330f0cfc300cc3033c0c00c00f0003030c
noncomputable def c3087tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d0fc403d00c433103c4c3d
noncomputable def c3087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3087tll c3087tlr
noncomputable def c3087trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc33f0ffc33c0ff030f08c03f00ccc3
noncomputable def c3087trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c3087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3087trl c3087trr
noncomputable def c3087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c3087tl c3087tr
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3087t⟩
theorem c3087tll_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tll.values = true := by
  decide +kernel
theorem c3087tlr_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tlr.values = true := by
  decide +kernel
theorem c3087tl_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3087tll c3087tlr (by decide +kernel) c3087tll_closed c3087tlr_closed
theorem c3087trl_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087trl.values = true := by
  decide +kernel
theorem c3087trr_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087trr.values = true := by
  decide +kernel
theorem c3087tr_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3087trl c3087trr (by decide +kernel) c3087trl_closed c3087trr_closed
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c3087tl c3087tr (by decide +kernel) c3087tl_closed c3087tr_closed
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 18304783357
noncomputable def c3088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc03d00c0c0c03c43c2
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3088t⟩
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  decide +kernel
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 18304791357
noncomputable def c3089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030f08c0300fc0f100f4c0c00c000c00c40c2
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3089t⟩
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  decide +kernel
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 18304799357
noncomputable def c3090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0fff30ff03030cc3f0f080f100f4c0c00c03303c33c03
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3090t⟩
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  decide +kernel
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 18307847377
noncomputable def c3091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c0c0c03c400e
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3091t⟩
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  decide +kernel
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 18311047377
noncomputable def c3092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f300c00e000fc0303080f10008c0c00c000c00c43c2
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3092t⟩
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  decide +kernel
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 18314247377
noncomputable def c3093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc003f00cc3f00083c200c0c0c03c400e
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3093t⟩
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  decide +kernel
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 18317447377
noncomputable def c3094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000fc0330fc3c200c0c0c03c400e
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3094t⟩
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  decide +kernel
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 18323847377
noncomputable def c3095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c0c0c03c400e
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3095t⟩
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  decide +kernel
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 18327047377
noncomputable def c3096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f300c00e000fc0303080f10008c0c00c000c00c43c2
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3096t⟩
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096t.values = true := by
  decide +kernel
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 18330247377
noncomputable def c3097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc003f00cc3f00083c200c0c0c03c400e
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3097t⟩
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  decide +kernel
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 18333447377
noncomputable def c3098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000fc0330fc3c200c0c0c03c400e
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3098t⟩
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  decide +kernel
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 18349447377
noncomputable def c3099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff000cc03f00c0020f08c0c00c000c03c403e
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3099t⟩
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099t.values = true := by
  decide +kernel
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 18355847377
noncomputable def c3100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc3c33f0c0330c0c00c033003c3c0c
noncomputable def c3100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f83c203c43f10c0803e
noncomputable def c3100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3100tll c3100tlr
noncomputable def c3100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c3ff0c0c3fcfbc03fc0fcc3
noncomputable def c3100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3100trl c3100trr
noncomputable def c3100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3100tl c3100tr
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3100t⟩
theorem c3100tll_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tll.values = true := by
  decide +kernel
theorem c3100tlr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tlr.values = true := by
  decide +kernel
theorem c3100tl_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3100tll c3100tlr (by decide +kernel) c3100tll_closed c3100tlr_closed
theorem c3100trl_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100trl.values = true := by
  decide +kernel
theorem c3100trr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100trr.values = true := by
  decide +kernel
theorem c3100tr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3100trl c3100trr (by decide +kernel) c3100trl_closed c3100trr_closed
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3100tl c3100tr (by decide +kernel) c3100tl_closed c3100tr_closed
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 18359047377
noncomputable def c3101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c0c0c03c403e
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3101t⟩
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  decide +kernel
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 18362247377
noncomputable def c3102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fff00c003300c03f0f080020308c0c00c000c03c403e
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3102t⟩
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  decide +kernel
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 18365447377
noncomputable def c3103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0fff30ff03030cc3f00f80f10f08c0c00c03303c33c03
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3103t⟩
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  decide +kernel
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 18304647397
noncomputable def c3104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc03f00c03f03c43c200c000c3030003
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3104t⟩
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  decide +kernel
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 18304695437
noncomputable def c3105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c3105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf337f3cf0f033c3cf00f1
noncomputable def c3105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c3105tll c3105tlr
noncomputable def c3105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fff0cc3ffc0ffcd0f0bc03f30cf3f
noncomputable def c3105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3105tl c3105tr
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3105t⟩
theorem c3105tll_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tll.values = true := by
  decide +kernel
theorem c3105tlr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tlr.values = true := by
  decide +kernel
theorem c3105tl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c3105tll c3105tlr (by decide +kernel) c3105tll_closed c3105tlr_closed
theorem c3105tr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tr.values = true := by
  decide +kernel
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3105tl c3105tr (by decide +kernel) c3105tl_closed c3105tr_closed
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 18304703437
noncomputable def c3106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3c0cf003c3fc3ff030f3f3033c3c3000c0c303cc3cf0
noncomputable def c3106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd0c34f0dfc3400d3034331fcf003103c7c0d
noncomputable def c3106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3106tll c3106tlr
noncomputable def c3106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cfc33c0ff03330c3c2300ffcd0f34fcd030bc03
noncomputable def c3106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcffc3f00fcc3f0cfc0ff
noncomputable def c3106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c3106trl c3106trr
noncomputable def c3106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3106tl c3106tr
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3106t⟩
theorem c3106tll_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tll.values = true := by
  decide +kernel
theorem c3106tlr_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tlr.values = true := by
  decide +kernel
theorem c3106tl_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3106tll c3106tlr (by decide +kernel) c3106tll_closed c3106tlr_closed
theorem c3106trl_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106trl.values = true := by
  decide +kernel
theorem c3106trr_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106trr.values = true := by
  decide +kernel
theorem c3106tr_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c3106trl c3106trr (by decide +kernel) c3106trl_closed c3106trr_closed
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3106tl c3106tr (by decide +kernel) c3106tl_closed c3106tr_closed
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 18304719437
noncomputable def c3107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c3107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff343cd3f34ccd3cf3f3c03c7ccd
noncomputable def c3107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c3107tll c3107tlr
noncomputable def c3107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3f0ffc330fccc3f00c303fc0fcc3
noncomputable def c3107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c3107trl c3107trr
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3107t⟩
theorem c3107tll_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tll.values = true := by
  decide +kernel
theorem c3107tlr_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tlr.values = true := by
  decide +kernel
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c3107tll c3107tlr (by decide +kernel) c3107tll_closed c3107tlr_closed
theorem c3107trl_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107trl.values = true := by
  decide +kernel
theorem c3107trr_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107trr.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c3107trl c3107trr (by decide +kernel) c3107trl_closed c3107trr_closed
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 18304775437
noncomputable def c3108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0330ffcfd03c4cfd0f08ffcf3f03fcf0f0030f0c0c3c33f3ffc
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3108t⟩
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108t.values = true := by
  decide +kernel
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 18304783437
noncomputable def c3109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fdf0f00f100c3c3030f03f1
noncomputable def c3109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f0bc0330fccff
noncomputable def c3109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3109tl c3109tr
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3109t⟩
theorem c3109tl_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tl.values = true := by
  decide +kernel
theorem c3109tr_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tr.values = true := by
  decide +kernel
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3109tl c3109tr (by decide +kernel) c3109tl_closed c3109tr_closed
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 18304799437
noncomputable def c3110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cfdf3f7c3c00c3c3030f00f1
noncomputable def c3110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c3110tl c3110tr
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3110t⟩
theorem c3110tl_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110tl.values = true := by
  decide +kernel
theorem c3110tr_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110tr.values = true := by
  decide +kernel
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c3110tl c3110tr (by decide +kernel) c3110tl_closed c3110tr_closed
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 18307847457
noncomputable def c3111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2f0c40f1c3c4c3c00c003cc0f0c31
noncomputable def c3111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fccce3f080cec33bc03
noncomputable def c3111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3111tl c3111tr
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3111t⟩
theorem c3111tl_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tl.values = true := by
  decide +kernel
theorem c3111tr_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tr.values = true := by
  decide +kernel
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3111tl c3111tr (by decide +kernel) c3111tl_closed c3111tr_closed
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 18314247457
noncomputable def c3112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08cf100083c2f0c40f100c303030f30f1
noncomputable def c3112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc0330fc0ff0f3b3cec0380ce3338003
noncomputable def c3112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3112tl c3112tr
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3112t⟩
theorem c3112tl_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tl.values = true := by
  decide +kernel
theorem c3112tr_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tr.values = true := by
  decide +kernel
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3112tl c3112tr (by decide +kernel) c3112tl_closed c3112tr_closed
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 18323847457
noncomputable def c3113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c033030f033c
noncomputable def c3113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3383c23338ff103c4cf1f3c7ff1
noncomputable def c3113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c3113tll c3113tlr
noncomputable def c3113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fff0cc3ffc0cfceff3bc03f30cf3f
noncomputable def c3113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3113tl c3113tr
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3113t⟩
theorem c3113tll_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tll.values = true := by
  decide +kernel
theorem c3113tlr_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tlr.values = true := by
  decide +kernel
theorem c3113tl_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c3113tll c3113tlr (by decide +kernel) c3113tll_closed c3113tlr_closed
theorem c3113tr_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tr.values = true := by
  decide +kernel
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3113tl c3113tr (by decide +kernel) c3113tl_closed c3113tr_closed
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 18330247457
noncomputable def c3114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4f3c00c0c3cf0f3f3c
noncomputable def c3114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce0c38f0efc38c0e00083c2003bc0e
noncomputable def c3114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3114tll c3114tlr
noncomputable def c3114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc0fcc3ff0fc033f3bfce000c303
noncomputable def c3114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3114trl c3114trr
noncomputable def c3114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c3114tl c3114tr
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3114t⟩
theorem c3114tll_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tll.values = true := by
  decide +kernel
theorem c3114tlr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tlr.values = true := by
  decide +kernel
theorem c3114tl_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3114tll c3114tlr (by decide +kernel) c3114tll_closed c3114tlr_closed
theorem c3114trl_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114trl.values = true := by
  decide +kernel
theorem c3114trr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114trr.values = true := by
  decide +kernel
theorem c3114tr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3114trl c3114trr (by decide +kernel) c3114trl_closed c3114trr_closed
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c3114tl c3114tr (by decide +kernel) c3114tl_closed c3114tr_closed
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 18333447457
noncomputable def c3115tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf3c31fcc433c00c0c3cf0f0f3c
noncomputable def c3115tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3bcce0f383c2f3c4ff1ffc4cce
noncomputable def c3115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3115tll c3115tlr
noncomputable def c3115trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3f0ffc330fccc3f00c303fc0fcc3
noncomputable def c3115trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c3115trl c3115trr
noncomputable def c3115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c3115tl c3115tr
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3115t⟩
theorem c3115tll_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tll.values = true := by
  decide +kernel
theorem c3115tlr_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tlr.values = true := by
  decide +kernel
theorem c3115tl_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3115tll c3115tlr (by decide +kernel) c3115tll_closed c3115tlr_closed
theorem c3115trl_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115trl.values = true := by
  decide +kernel
theorem c3115trr_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115trr.values = true := by
  decide +kernel
theorem c3115tr_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c3115trl c3115trr (by decide +kernel) c3115trl_closed c3115trr_closed
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c3115tl c3115tr (by decide +kernel) c3115tl_closed c3115tr_closed
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 18339847457
noncomputable def c3116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fccfef3fbc03f0c40f100c0c3cf0f03c2
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3116t⟩
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  decide +kernel
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 18365447457
noncomputable def c3117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f83c233fbc3100c0c3cf0f00f1
noncomputable def c3117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c3117tl c3117tr
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3117t⟩
theorem c3117tl_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tl.values = true := by
  decide +kernel
theorem c3117tr_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tr.values = true := by
  decide +kernel
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c3117tl c3117tr (by decide +kernel) c3117tl_closed c3117tr_closed
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 18304655477
noncomputable def c3118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd03c70f1033703c30f3c3000c0c3000f3c3c
noncomputable def c3118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff003f00cc3fcf08fc2300bc020f0bfc2
noncomputable def c3118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3118tl c3118tr
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3118t⟩
theorem c3118tl_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tl.values = true := by
  decide +kernel
theorem c3118tr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tr.values = true := by
  decide +kernel
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3118tl c3118tr (by decide +kernel) c3118tl_closed c3118tr_closed
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 18304663477
noncomputable def c3119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd00340f1c3c700df0f303c30f3c3000c0c3000f0031
noncomputable def c3119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0fff00f003300c03f3f083c2cf080c2300bc02c30bfc2
noncomputable def c3119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3119tl c3119tr
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3119t⟩
theorem c3119tl_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tl.values = true := by
  decide +kernel
theorem c3119tr_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tr.values = true := by
  decide +kernel
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3119tl c3119tr (by decide +kernel) c3119tl_closed c3119tr_closed
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 18304679477
noncomputable def c3120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cd03c70f1c33703c30f3c3000c0c3000f3c3c
noncomputable def c3120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03ff00c03f30fffc2c00f3c2f0083c23f08c03
noncomputable def c3120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3120tl c3120tr
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3120t⟩
theorem c3120tl_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tl.values = true := by
  decide +kernel
theorem c3120tr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tr.values = true := by
  decide +kernel
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3120tl c3120tr (by decide +kernel) c3120tl_closed c3120tr_closed
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 18304695477
noncomputable def c3121tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303c00cf3c03c3ccc0c03c0c0f003300ccc33030000c030303c0c33330
noncomputable def c3121tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccdf333730cdf033430cd033340cf100337333cf0cf0333c003c4c0cd
noncomputable def c3121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c3121tll c3121tlr
noncomputable def c3121trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c003cc00c03c2cf308fcc23000f30c23c308f002cf33730020c3083cc2
noncomputable def c3121trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff30cffc33f0ccfcc03ff00ff3cc3cc30cf0c33f30c303f
noncomputable def c3121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c3121trl c3121trr
noncomputable def c3121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c3121tl c3121tr
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c3121t⟩
theorem c3121tll_closed : every (GhostNGram.checkLocal c3121M c3121S 2) c3121tll.values = true := by
  decide +kernel
theorem c3121tlr_closed : every (GhostNGram.checkLocal c3121M c3121S 2) c3121tlr.values = true := by
  decide +kernel
theorem c3121tl_closed : every (GhostNGram.checkLocal c3121M c3121S 2) c3121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c3121tll c3121tlr (by decide +kernel) c3121tll_closed c3121tlr_closed
theorem c3121trl_closed : every (GhostNGram.checkLocal c3121M c3121S 2) c3121trl.values = true := by
  decide +kernel
theorem c3121trr_closed : every (GhostNGram.checkLocal c3121M c3121S 2) c3121trr.values = true := by
  decide +kernel
theorem c3121tr_closed : every (GhostNGram.checkLocal c3121M c3121S 2) c3121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c3121trl c3121trr (by decide +kernel) c3121trl_closed c3121trr_closed
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 2) c3121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c3121tl c3121tr (by decide +kernel) c3121tl_closed c3121tr_closed
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 18304719477
noncomputable def c3122tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc33c303f0c033303c0c00c30000c03030cc0c03c30
noncomputable def c3122tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cc3c0f0f33c3ccc0f00c3c300f3c03c0c0f0cc3c
noncomputable def c3122tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c3122tlll c3122tllr
noncomputable def c3122tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3337c0cd0c33730cd003c400cdf0cf0333ccccf0c0cd
noncomputable def c3122tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc08fc020cc0b3302cc008f002f33343ccdcf3373c02
noncomputable def c3122tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c3122tlrl c3122tlrr
noncomputable def c3122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c3122tll c3122tlr
noncomputable def c3122trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00cc003f000f3003cf308fcc2cc308f0c20f30803c2
noncomputable def c3122trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3030c3303ccc0cf30300c0cc303f300f3c033f00fc303
noncomputable def c3122trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c3122trll c3122trlr
noncomputable def c3122trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ff3cc33f30cc03f3330fccc30c30f30c33c30c3cc3
noncomputable def c3122trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff0cfc333f003fc033f330ffcc3f0f0fcc33f
noncomputable def c3122trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c3122trrl c3122trrr
noncomputable def c3122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245955) c3122trl c3122trr
noncomputable def c3122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c3122tl c3122tr
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 6 3 2 0x3f30fc300), c3122t⟩
theorem c3122tlll_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tlll.values = true := by
  decide +kernel
theorem c3122tllr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tllr.values = true := by
  decide +kernel
theorem c3122tll_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c3122tlll c3122tllr (by decide +kernel) c3122tlll_closed c3122tllr_closed
theorem c3122tlrl_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tlrl.values = true := by
  decide +kernel
theorem c3122tlrr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tlrr.values = true := by
  decide +kernel
theorem c3122tlr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c3122tlrl c3122tlrr (by decide +kernel) c3122tlrl_closed c3122tlrr_closed
theorem c3122tl_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c3122tll c3122tlr (by decide +kernel) c3122tll_closed c3122tlr_closed
theorem c3122trll_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trll.values = true := by
  decide +kernel
theorem c3122trlr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trlr.values = true := by
  decide +kernel
theorem c3122trl_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c3122trll c3122trlr (by decide +kernel) c3122trll_closed c3122trlr_closed
theorem c3122trrl_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trrl.values = true := by
  decide +kernel
theorem c3122trrr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trrr.values = true := by
  decide +kernel
theorem c3122trr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c3122trrl c3122trrr (by decide +kernel) c3122trrl_closed c3122trrr_closed
theorem c3122tr_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245955) c3122trl c3122trr (by decide +kernel) c3122trl_closed c3122trr_closed
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 2) c3122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c3122tl c3122tr (by decide +kernel) c3122tl_closed c3122tr_closed
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 18304735477
noncomputable def c3123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff00cc3f0f0bcfdf00b00303f7c3c03c7c3000c0c3030f0cfd
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3123t⟩
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  decide +kernel
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 18304759477
noncomputable def c3124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3ff0ff003f0083c2f00ccfd03c40fd30f003030c3c30f0f3cfd
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3124t⟩
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  decide +kernel
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 18304783477
noncomputable def c3125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03f4cfdf3f7c3c03c7c3000c0c3030f03f1
noncomputable def c3125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ff003f0083c2f00c0ff
noncomputable def c3125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3125tl c3125tr
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3125t⟩
theorem c3125tl_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125tl.values = true := by
  decide +kernel
theorem c3125tr_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125tr.values = true := by
  decide +kernel
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3125tl c3125tr (by decide +kernel) c3125tl_closed c3125tr_closed
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 18304799477
noncomputable def c3126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00200f0bf0fd0c3f4f0fd3c008f03cfc0f3f030000c0f0300c0f000f1
noncomputable def c3126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc03ff3c3fff0ff0cffff03f003fc303f3c00ff0033c0fc30ff
noncomputable def c3126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c3126tl c3126tr
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3126t⟩
theorem c3126tl_closed : every (GhostNGram.checkLocal c3126M c3126S 2) c3126tl.values = true := by
  decide +kernel
theorem c3126tr_closed : every (GhostNGram.checkLocal c3126M c3126S 2) c3126tr.values = true := by
  decide +kernel
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 2) c3126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c3126tl c3126tr (by decide +kernel) c3126tl_closed c3126tr_closed
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 18304647537
noncomputable def c3127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c3127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f0bc0330fccff
noncomputable def c3127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3127tl c3127tr
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3127t⟩
theorem c3127tl_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tl.values = true := by
  decide +kernel
theorem c3127tr_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tr.values = true := by
  decide +kernel
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3127tl c3127tr (by decide +kernel) c3127tl_closed c3127tr_closed
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 18304655557
noncomputable def c3128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0bc0330fc0f100c003c30f00cd
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3128t⟩
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  decide +kernel
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 18304663557
noncomputable def c3129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fff00c3c2300c03f03340f10034c3c00c003c00c40c2
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3129t⟩
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129t.values = true := by
  decide +kernel
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 18304679557
noncomputable def c3130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc03f00c03f03c40cd00c003c30f03c2
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3130t⟩
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130t.values = true := by
  decide +kernel
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 18304695557
noncomputable def c3131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03ffcc3f00ff0330fc0f10334c3c00c03303cf03c2
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3131t⟩
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131t.values = true := by
  decide +kernel
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 18304703557
noncomputable def c3132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080f103340c20cf0f3c00c003c30f0331
noncomputable def c3132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3f0cfcf3f330fcc3f00cf03fc0c03f
noncomputable def c3132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c3132tl c3132tr
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3132t⟩
theorem c3132tl_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132tl.values = true := by
  decide +kernel
theorem c3132tr_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132tr.values = true := by
  decide +kernel
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c3132tl c3132tr (by decide +kernel) c3132tl_closed c3132tr_closed
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 18304711557
noncomputable def c3133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f030fc03fc0fcc30c080f10334c3c00c03303cf03c2
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3133t⟩
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 1) c3133t.values = true := by
  decide +kernel
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 18304719557
noncomputable def c3134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03ffcc30c0ff0330fc0cd0f08f3c00c0c3c03c7c03
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3134t⟩
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 1) c3134t.values = true := by
  decide +kernel
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 18304735557
noncomputable def c3135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0fd00c0c3c03c43c2
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3135t⟩
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135t.values = true := by
  decide +kernel
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 18304759557
noncomputable def c3136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0fd00c0c3c03c43c2
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3136t⟩
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  decide +kernel
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 18304775557
noncomputable def c3137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd03c43f103f43fc3ff0c3c00c03f0f0f3ffc
noncomputable def c3137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c23ff7ffdf00c0ff
noncomputable def c3137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3137tl c3137tr
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3137t⟩
theorem c3137tl_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137tl.values = true := by
  decide +kernel
theorem c3137tr_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137tr.values = true := by
  decide +kernel
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3137tl c3137tr (by decide +kernel) c3137tl_closed c3137tr_closed
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 18304783557
noncomputable def c3138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c0c3cf0f00fd
noncomputable def c3138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f0bc0330fccff
noncomputable def c3138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3138tl c3138tr
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3138t⟩
theorem c3138tl_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tl.values = true := by
  decide +kernel
theorem c3138tr_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tr.values = true := by
  decide +kernel
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3138tl c3138tr (by decide +kernel) c3138tl_closed c3138tr_closed
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 18304791557
noncomputable def c3139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0fd00c0c3c03c43c2
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3139t⟩
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139t.values = true := by
  decide +kernel
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 18304799557
noncomputable def c3140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03fc0fcfd03f4cfd0f08f3cfcf0c3c00c0330f0f00f1
noncomputable def c3140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfcc3f0f0ffc3f0fc0ff
noncomputable def c3140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c3140tl c3140tr
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3140t⟩
theorem c3140tl_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tl.values = true := by
  decide +kernel
theorem c3140tr_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tr.values = true := by
  decide +kernel
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c3140tl c3140tr (by decide +kernel) c3140tl_closed c3140tr_closed
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 18314247577
noncomputable def c3141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc0ce000fc0300083c200c0c3c03c400e
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3141t⟩
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141t.values = true := by
  decide +kernel
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 18323847577
noncomputable def c3142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03ffcc3f00ff0330fc0f10f08c3c00c03303cf00ce
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3142t⟩
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142t.values = true := by
  decide +kernel
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 18327047577
noncomputable def c3143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3380f103083c20cf0f3c00c003c30f0331
noncomputable def c3143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3f0cfcf3f330fcc3f00cf03fc0c03f
noncomputable def c3143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c3143tl c3143tr
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3143t⟩
theorem c3143tl_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143tl.values = true := by
  decide +kernel
theorem c3143tr_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143tr.values = true := by
  decide +kernel
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c3143tl c3143tr (by decide +kernel) c3143tl_closed c3143tr_closed
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 18330247577
noncomputable def c3144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f030fc03fc0fcc30f080f10c08c3c00c03303cf00ce
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3144t⟩
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144t.values = true := by
  decide +kernel
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 18333447577
noncomputable def c3145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03ffcc30c0ff0330fc3c20338f3c00c0c3c03c7c03
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3145t⟩
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  decide +kernel
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 18355847577
noncomputable def c3146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe03c43f10f083fc3ff0c3c00c03f0f0f3ffc
noncomputable def c3146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffffe0ff8ffef00c0ff
noncomputable def c3146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3146tl c3146tr
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3146t⟩
theorem c3146tl_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tl.values = true := by
  decide +kernel
theorem c3146tr_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tr.values = true := by
  decide +kernel
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3146tl c3146tr (by decide +kernel) c3146tl_closed c3146tr_closed
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 18365447577
noncomputable def c3147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03fc0ccfe0f080fef3f8f3cfcf0c3c00c0330f0f00f1
noncomputable def c3147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfcc3f0f0ffc3f0fc0ff
noncomputable def c3147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c3147tl c3147tr
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3147t⟩
theorem c3147tl_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tl.values = true := by
  decide +kernel
theorem c3147tr_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tr.values = true := by
  decide +kernel
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c3147tl c3147tr (by decide +kernel) c3147tl_closed c3147tr_closed
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 18304647597
noncomputable def c3148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff00cc3f03c403030f03c2
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3148t⟩
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  decide +kernel
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 18387855217
noncomputable def c3149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03430f1033c43ff130fc0cff0000c0c03003cc000f1
noncomputable def c3149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc303f0fcfc00ff3c00cf3c300f0803ce03f38ffc3
noncomputable def c3149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c3149tl c3149tr
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c3149t⟩
theorem c3149tl_closed : every (GhostNGram.checkLocal c3149M c3149S 2) c3149tl.values = true := by
  decide +kernel
theorem c3149tr_closed : every (GhostNGram.checkLocal c3149M c3149S 2) c3149tr.values = true := by
  decide +kernel
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 2) c3149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c3149tl c3149tr (by decide +kernel) c3149tl_closed c3149tr_closed
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 18368671217
noncomputable def c3150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c23034002c00b0f1003703100c003103c700d
noncomputable def c3150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03fc0fcc3f000cc030f0b3c23f0bc03
noncomputable def c3150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3150tl c3150tr
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3150t⟩
theorem c3150tl_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tl.values = true := by
  decide +kernel
theorem c3150tr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tr.values = true := by
  decide +kernel
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3150tl c3150tr (by decide +kernel) c3150tl_closed c3150tr_closed
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 18387879217
noncomputable def c3151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce3034f0d0f08f3100c033030c40f1
noncomputable def c3151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cff0c3f00f303fc0fcc3
noncomputable def c3151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c3151tl c3151tr
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3151t⟩
theorem c3151tl_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tl.values = true := by
  decide +kernel
theorem c3151tr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tr.values = true := by
  decide +kernel
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c3151tl c3151tr (by decide +kernel) c3151tl_closed c3151tr_closed
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 18368695237
noncomputable def c3152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc0d00c000c03c43c2
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3152t⟩
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  decide +kernel
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 18368695257
noncomputable def c3153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030f08c0300fc00d303403100c000c03c40c2
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3153t⟩
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153t.values = true := by
  decide +kernel
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 18368695277
noncomputable def c3154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f300c3c2000fc03000800d303403100c000c03c40c2
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3154t⟩
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154t.values = true := by
  decide +kernel
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
