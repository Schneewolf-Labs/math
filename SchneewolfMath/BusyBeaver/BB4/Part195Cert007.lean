import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def c1030M : Machine 4 := unpackMachine4 24853287397
noncomputable def c1030tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32fc300f100c830c00c0c0cf030f0c
noncomputable def c1030tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf20cc8f32fccbcf2
noncomputable def c1030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1030tll c1030tlr
noncomputable def c1030trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c003030cfcefc38ccef33bfce
noncomputable def c1030trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c1030trl c1030trr
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030tll_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tll.values = true := by
  decide +kernel
theorem c1030tlr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tlr.values = true := by
  decide +kernel
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1030tll c1030tlr (by decide +kernel) c1030tll_closed c1030tlr_closed
theorem c1030trl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030trl.values = true := by
  decide +kernel
theorem c1030trr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030trr.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c1030trl c1030trr (by decide +kernel) c1030trl_closed c1030trr_closed
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 725383397
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccce3f380fd30f4f3d0fcbcf1fcc40f10c3003030c0f30f0c7ff1
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 2133287397
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3230cbc3233c7f0c03c7cf10c30c0cf03033000c3030ccc0f0c
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00ccfceff3800ff33bf0e333bff2f3c83f2f0383ce
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 8533287397
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3203c4c32f0cbc0c00c000c303030c
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303ff0ef3c83f2f038cce
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 11093287397
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc803230cbc32f03030c00c000c30300f1
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0ff03bf0e0fc800e3038cce
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 16213287397
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf130c8f3130c7c31fcc430c3c30c0c00c0330f033f0c
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc033333bcce00ffc0efc3bcf23ccbf320fc80ce
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 21333287397
noncomputable def c1036tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f0cfc33c0c00c00f0303030c
noncomputable def c1036tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fcc8c32f3300f10fc7c32
noncomputable def c1036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1036tll c1036tlr
noncomputable def c1036trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f38ccef33bc0e0fc8ff2ffcbf0e
noncomputable def c1036trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f00cc33300ffc3f
noncomputable def c1036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1036trl c1036trr
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1036t⟩
theorem c1036tll_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tll.values = true := by
  decide +kernel
theorem c1036tlr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tlr.values = true := by
  decide +kernel
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1036tll c1036tlr (by decide +kernel) c1036tll_closed c1036tlr_closed
theorem c1036trl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036trl.values = true := by
  decide +kernel
theorem c1036trr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036trr.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1036trl c1036trr (by decide +kernel) c1036trl_closed c1036trr_closed
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 23893287397
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8c32fc300f1f0cbc0c0c3000c00c03303030f0c
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc033333bcce00fcf0efc38c0ef3c83f2f0380ce
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 2197287397
noncomputable def c1038tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ccfc300c0c3333000c30300cc30f0
noncomputable def c1038tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf13fc40f1fc330cccf30cf1
noncomputable def c1038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1038tll c1038tlr
noncomputable def c1038trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0cffce33383ce3f38033
noncomputable def c1038trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cc0ff3cfff3003fc0f
noncomputable def c1038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1038trl c1038trr
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1038t⟩
theorem c1038tll_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tll.values = true := by
  decide +kernel
theorem c1038tlr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tlr.values = true := by
  decide +kernel
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1038tll c1038tlr (by decide +kernel) c1038tll_closed c1038tlr_closed
theorem c1038trl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trl.values = true := by
  decide +kernel
theorem c1038trr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trr.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1038trl c1038trr (by decide +kernel) c1038trl_closed c1038trr_closed
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 3477287397
noncomputable def c1039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0cfc33c0c00c000c303030c
noncomputable def c1039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cb0f10cc733103c40f2
noncomputable def c1039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1039tll c1039tlr
noncomputable def c1039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef338f0effc8c0ef03bf0e
noncomputable def c1039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3cc0ff03fcf3f0ccf33fccc00f
noncomputable def c1039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1039trl c1039trr
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1039t⟩
theorem c1039tll_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tll.values = true := by
  decide +kernel
theorem c1039tlr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tlr.values = true := by
  decide +kernel
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1039tll c1039tlr (by decide +kernel) c1039tll_closed c1039tlr_closed
theorem c1039trl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039trl.values = true := by
  decide +kernel
theorem c1039trr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039trr.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1039trl c1039trr (by decide +kernel) c1039trl_closed c1039trr_closed
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 4757287397
noncomputable def c1040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c730c3c33f0c3033c0c00c000cc03030c
noncomputable def c1040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbf32c3c8cf20ccb332c0c8c32f0c8f32
noncomputable def c1040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1040tll c1040tlr
noncomputable def c1040trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0e333bcce303bc0ecfc8ff2ffc8f0e
noncomputable def c1040trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3f00f303fc0ffccfcf330cfc333ccc00f
noncomputable def c1040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1040trl c1040trr
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1040t⟩
theorem c1040tll_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tll.values = true := by
  decide +kernel
theorem c1040tlr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tlr.values = true := by
  decide +kernel
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1040tll c1040tlr (by decide +kernel) c1040tll_closed c1040tlr_closed
theorem c1040trl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trl.values = true := by
  decide +kernel
theorem c1040trr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trr.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1040trl c1040trr (by decide +kernel) c1040trl_closed c1040trr_closed
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 8597287397
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c43f2333bc0c00c000c303030c
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3cc0ff03fcf3f0ccf33fccc00f
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 11157287397
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc800efccbc323ccbcf200c830c03c4c0c00c000cf030c32
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3c00ffccfcf3303cc33f0ccccef03bf0e00ccf33
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 16277287397
noncomputable def c1043tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9e80be6e9025f7bfb591f9580002810000000ca0409780bed64000000006000000070a1c0001e6fb49009796fed64
noncomputable def c1043tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4bf20017cb80000065382000e000e059f9996f7bf9027b7bf9ba5f998005bf97e6602defe5f99def7bf9
noncomputable def c1043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42571130601) c1043tll c1043tlr
noncomputable def c1043trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4bf202fa6dc00037da4834bf2000163c004dfcdf764bf25bdfd392fcdef7f4e00125f37dd80000e14483
noncomputable def c1043trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25f7f373ec004f9be7eb025e5f373ec0978003cc34bf37bfa6dc00497daebf00137f6bafc00480707d3
noncomputable def c1043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304754645431) c1043trl c1043trr
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304731287374) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5efe2dfde6f805f5ef72dee02dc0385fcd2f9a00140018000), (unpackWindows 4 3 5 0x4bf204bc0048000), c1043t⟩
theorem c1043tll_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tll.values = true := by
  decide +kernel
theorem c1043tlr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tlr.values = true := by
  decide +kernel
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42571130601) c1043tll c1043tlr (by decide +kernel) c1043tll_closed c1043tlr_closed
theorem c1043trl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043trl.values = true := by
  decide +kernel
theorem c1043trr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043trr.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304754645431) c1043trl c1043trr (by decide +kernel) c1043trl_closed c1043trr_closed
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304731287374) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 21397287397
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380330fc80f10fc4cce3f30cccf33030c00c00f00333fcc
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 23957287397
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380ce03c83f23038f0cfc3000c00c03300c300f1
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffcf300fcc3ff0ccf33f33803330cff33
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 213359437
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033338fce0fc83cd03c8c0e03c403c0cf0cf000c0c303fc00cd
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 85311497
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7e1d75d00010654a06fa58003fa1002f9fc3ba017d7e0c5d4002e3fc3ba00000003281d2f401ff30000032b2b9c0001f832ae017d000058c000000006034b40000180000001cae734bd7f3fcc0
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e000f52c00bc195d4bbe963fc34cc00767f0676be96000100efa5e7f0d3305f5fcfe0b8003c19591605f401fe0b800032a5382be979fe7fa40000065382000e000e4580070ff0676
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3274258227177) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3f9f807fcff23fe60cae7f01fe1f8300018000), (unpackWindows 4 3 5 0x5f4005efa58000), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3274258227177) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 149295497
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fcce330fff2cfc8ff2333b00d03c70f13cf00300cf333cfcf03f2
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 149319497
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2c3c700dc0c7f3c00c40f1ccf3c3c0cf303c00c003c30f0f3c
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc3000cccef338c033038ff2ffc83f233cbcf2cfcbc0e
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 149375497
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d03f40f1fcf3031c3c433cccf0c3c00c0c30f0f0f3c
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3333bccef00cff2ffc83f233cbcf2cfcbc0e
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 149399497
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4cf2c0c40f1c3c733c3cf3c3c00c0c3c0cf3f3c
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fcce300fc03ffcbc0e0fcb3f23fc8cce
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 149415497
noncomputable def c1052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0cfce330c3f20ff73fd333b03d03c43f13fc003033c03f00cf30fd
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  decide +kernel
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 213295497
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdc3c7f3c03c40cdccf303c0cf3c3000c0c3000f0f3c
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30fccec038cce300f3f23fcbc32c0c8c320fcbff2
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 213359497
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf032fc0c8c03200334c0cdcc0c8c03c00cf33030000c03030000f000f1
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc0c30c3cc00c03030cc0f300e0c338c00e303c803f20c0383003
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 213375497
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdc3c7f3c03c40fdccf3c3c0cf3c3000c0c3030f0f3c
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30fccec038ccef00f3f23fcbc32c0c8c320fcbff2
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 213415497
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc43f000c0c303cc033c
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cfce330cccec03b30ec33b3ce
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 213439497
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc30f0c0cec03b30e33380f103f433000c0c300cf03f2
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 1557287497
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccc3f30ccce3fcbff2f3383f203c70f13cf00300cf333cfcf33f2
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 2837287497
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f200c40f1c3c733c3cf303c00c003c0cf3f3c
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30f00fc00cc03330cccef33bff2cfc8ff23038003
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 4117287497
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203c70f100c8f3c00c033cccf3f3c
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff338cc3f30fff20fcb3f23fc8cce
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 9237287497
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3c0ce3338cc330c40f100c03300cf03f2
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 22037287497
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fcfc33f38cc3c0fccce3fc43f203c40300cc033c33c43ce
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 10837287497
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fc8f3230cbc32fcc833c03c4c3c00c003cf0f0032
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0f0c3c00ffc0ccc3303cc03f00ff0e303bc0e3338f03
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 725295497
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13334f3cfcf00f1f0f033c00c3c30c0f333c
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3ffc8cce0fcb3f23fcbcce
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 725303497
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc034ccd03c7f3c00c70f1ccf3c3c0cf003c00c3c30c0f0f3c
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc33333bccef0ccff2ffc83f203cb0f2cfc8c0e
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 725311497
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3333bc33003bccd0fcb00e033433c03c7c3000c0c30f0f0ccd
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 725335497
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3333bccd0fcbc3303c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 725343497
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5a3664d04ea01d98b4000599664d00011b30a0400000032810000cb30a067558003b2504eb665a2c0000598e99c04ea01da2c013a800058c00000000602ab48000180000001ba67013ada368b0
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x26cb32aec009c6ccabb0026000eaec003c6cc7169d56000120c0098eccabb000e3b31c580005985382000e000dc58009c6d1b5500263b46d54009b2d1b5500000194e08003b2cc716
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2565655381) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x168daccb00768da2cb44768c6cc65983b300018000), (unpackWindows 4 3 5 0x4ea004e7558000), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2565655381) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 725351497
noncomputable def c1069tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae6e000e7a2ebb80739e800013d39b5000a8f4ecdc002b3d3b37015bcf4e58c000001c2a700004f4e18000000000602eb48000180056e00016300003870a9c
noncomputable def c1069tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b758003d25057201cf576b9bce739e80000000ca0400069c3281ae6e39ce7a2ebbce739e8ae6e01ce7a2ebb8e739e8036e39ce7a00dbce739e8
noncomputable def c1069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58922056168) c1069tll c1069tlr
noncomputable def c1069trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x56f39e9cb80004e7a736000e000e058003e9c3816056e01e9cb815cce73d5d00000194e0ab75ce73d5d001a39cf57415c8e73d5d001b39cf5740003865382
noncomputable def c1069trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8003bc3002ba70ef0eb75ce7abbb001b39eaeec15cce7abbbadd639eaeec0068e7abbb002b39e9d9ab758000483057201eaeec15c8e7abbb
noncomputable def c1069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2833753958) c1069trl c1069trr
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986493820253) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x273d0e7a00f539cc73980739e9da70c0018000), (unpackWindows 6 3 5 0x15c82b7002a0036b758000), c1069t⟩
theorem c1069tll_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tll.values = true := by
  decide +kernel
theorem c1069tlr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tlr.values = true := by
  decide +kernel
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58922056168) c1069tll c1069tlr (by decide +kernel) c1069tll_closed c1069tlr_closed
theorem c1069trl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trl.values = true := by
  decide +kernel
theorem c1069trr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trr.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2833753958) c1069trl c1069trr (by decide +kernel) c1069trl_closed c1069trr_closed
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986493820253) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 725375497
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfcfd0fc8cce0cf00f100c3c30f0f0cfd
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 725383497
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3cf0c433c00c3c30f0f0f3c
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cccce33f7cfd0fcbcce
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 725391497
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfc0ef3f43f2333833c03c4c3c00c3c30f0f0cfd
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 789295497
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f13c037cf3c3c0c400f100cf3c33c000c3c030f00f00f3c
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcc30f3cc3cc33f30cf3b33ce00fc830cecc33b3033
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 789375497
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3cf0c433c00c3c30f0f0f3c
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cccce33f7cfd0fcbcce
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 789399497
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfcce0fc8ccef0cfc3103c4f3c00c033cfcf3c3d
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 2197287497
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cefc3c403f2003c4ff3cffcf0f0f10fcf00f3cf3cf3c03c000c3c03000cf33f3c
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cffcfcf33f33cfccf00f0c3ccf033fc0cff3ceccf38f3cecc0cc33f3
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 3477287497
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f33383f2f03bc3333cb03103c7c3c00c0c3c0cf3cf2
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 4757287497
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203c70f1c0c8f3c00c033cccf3f3c
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff338cf3f3cfff20fcb3f23fc8cce
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 11157287497
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f30cfc0e333bc330fc833c03c4c3c00c003cf0f0c0e
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 16277287497
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc3f333bcce33cfc3103c4f3c00c033cfcf03f2
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 23957287497
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f3338cf303c40300cf03f2
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 6165287497
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff100fc800f1033c433f133fc0033c000c00f30303c003fc
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33f0ff33003ccf0f0c3cc3cf30f3380fcec00cf03f3
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 2517287497
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f1033c400fc033f000f130fc0cff0000c0c03003cc0033c
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c3cf30c03c3f0f00f380fce00fc830ce0f33830f3
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 11477287497
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3bf0e0fc8ff2f0380f10cc833c00c0c3c3cf0cf2
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3fcfff3333ff3333cffcef338fcef0cfcf3
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 149311597
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c30ce0030c03f2fc0c800f20c038303200c340032003c40030000f0033c00034f032
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 149319597
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0cf0e0fc8c0e333830d03c400d00c403000f033c0cc40f2
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 149383597
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c3ce3f380ce0cf43f23338ff103c4cf130c40300cc033c3cc403d
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 2837287597
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3338c0e3c380c303c833103c433c00c003c00c43f2
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 4117287597
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c0cc30003c30ce00fc8300e0030ff0320c0c8f032003c40030000f0033c000c800f2
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 10517287597
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3233c833230cbc323cc833c03c4c3c00c003cf0f0032
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf003c30f033ff0e333830e0fcbc0e3c380c3
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 15637287597
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc3ce0338cce3f38ff103c4cf130c40300cc033c3cc43f2
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 1813287597
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033ff0e0fcbc0e33380f10cc8c3c00c003c0cf0cf2
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 4373287597
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cffc3bc0e0c38cce0fc833233c833c00c0c3c03c400e
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 5653287597
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe000e0580038e13da2000109a0e0a9dd800038200000194e0bbbb800050ed9ce0000e08000000328139ce0000e0a9dd800a9dc00000000600000007099c000e38327b3bb38000382
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14e8153a6fed3a054e9be9da000a74fed1c00030ac1470070c3300283831d3c14e8070de20000384d00c07d807064e00283863aea9dd8003bc2ed3a00037880004193a1f
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2876017577658) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x70980701c1800280018000), (unpackWindows 10 3 5 0x3b4e829da7774ed000a7767d9ce739c0038000), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2876017577658) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 8213287597
noncomputable def c1095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033ff0e0fcbc0e33380f10cc8c3c00c03300cf0cf2
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  decide +kernel
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 9493287597
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c80f10cc833c00c003c30f0331
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccce030cf0e0fc8c0ef03bf0e
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 10773287597
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cff03bf0e333833233c833c00c0c3c03c43f2
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 12053287597
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2fcc83323cc8cf230c80f100cbc3c00c0c3c0cf3c32
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c0c3003c003fc38cce0c0fc0f
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 14613287597
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc303fff0e0fcbc0e33380f10cc833c00c0c3c3cf0cf2
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 17173287597
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33380c33c38c0ef03bf0e33c80f10cc8c3c00c003c0cf03f2
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 18453287597
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cf20fc8c0e0cf00f100c003c30f0332
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30cc3f3cfff03fc38ccef00c0c3
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 21013287597
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c43f10cc833c00c03f030f0f3c
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3bfce030ccce3fcbc0efc3bcce
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 22293287597
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc433233c8f3c00c0c3c0cf00f1
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffce030fccef03bf0e3338fce
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 23573287597
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0fff03bf0e333833233c833c00c0c3c03c43f2
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 24853287597
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc8cf20fc8f3c00c0c3c0cf00f1
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0c30f0cfcefc38ccef33bfce
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 10965287597
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033ff0e0fcbc0e33380f10cc833c00c0c3c3cf0cf2
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 789295597
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c73f00cf333000c30300cc30f0
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3ce3f383f23fc4c0d3c34cce
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 789311597
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cbf00d0cc37c03200cf000f1000c0c03cf00f0f00d
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf30f33c3cff0f3cc03830cefc0c8c0f200fc830f3
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 789383597
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03cc3f230f4f3d33380f1f3c7c3100c033cfcc7ff1
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 2197287597
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c73f00cf333000c30300cc30f0
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303c3ce3fc43f23338fce
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 4757287597
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cb30323c0cbf03200cf000f1000c0c03cf00f3c032
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c0cf33c03ff00fcc3ccf0f3cc03830ce0c3cff0f3
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 16277287597
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcfce0fc8cce03cc0f1f3c7c3100c033cfcc7ff1
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 88519257
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30fc8c0e333800d0c3403100c000c03c40f2
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 88519297
noncomputable def c1114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccce000c30d00c000c03c43f2
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1114t⟩
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  decide +kernel
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 88519457
noncomputable def c1115tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc700f1303c4c33100cc70331003c700fcc00f000fcc03c00030c00c000f0000f03031
noncomputable def c1115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf233c343f0d03c34c30d0cc370f0d00c34cc0d0f0340c0d30fc4300dc3037030d
noncomputable def c1115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1115tll c1115tlr
noncomputable def c1115trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ce3cc3800ce0cc38cff20ffcb330e03fc8c3f20cfc803f2333c83cf2c0fcb0ff2
noncomputable def c1115trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3c300f0f03c3c030cc3030030cc0c300c0cf3ce3000c33cecc338f0ceccf3b0303
noncomputable def c1115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1115trl c1115trr
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c1115t⟩
theorem c1115tll_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tll.values = true := by
  decide +kernel
theorem c1115tlr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlr.values = true := by
  decide +kernel
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1115tll c1115tlr (by decide +kernel) c1115tll_closed c1115tlr_closed
theorem c1115trl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trl.values = true := by
  decide +kernel
theorem c1115trr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trr.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1115trl c1115trr (by decide +kernel) c1115trl_closed c1115trr_closed
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 152519217
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3f23038cce003430d00c003103c40f2
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 1560519217
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf33380c30c3403003c43f2
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 14360519217
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fc8cce030c30d00c0c3003c40cd
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 728519277
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cc34f0dfc370f100c0c0c03c430d
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3333bcce03ccff2f0c83f2cfcbff2
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 728519337
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3f233380f100c000c303030d
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 728519457
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3f233380f100c0c3cf0c430d
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 728519477
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3f2333830d00c0c3c03c7c32
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 728519537
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f380f30fc83f10c34cce3ff0cfc0ff0c3c00c03f003f00f1
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 792519217
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x194e0810abe739d9042b39ce76410a96cf9d90000f9d9f040004e767c1042b67ce76410a80b67a90000fb320740004ecc81d042a00014340000000180aa920000a040000003281000001b207400059f67c1
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x84e76ab3002167daacc0083e76ab38554000120c0083e73b56002139ced580080003ab300205b3ed58003be7663e000f39d98fa1550005b2600013b3ce080038003616000f67d98f800859f3b56
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65860482) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139d9f3b59f6016d39cdf39d9f32d9e00140018000), (unpackWindows 4 3 5 0x42a00421550000), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65860482) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 15000519217
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33730d3c340cd03c70f100c0c30f0c030d
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0f300ff03f333bcce0fcb3f23fc80f3
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 7896559217
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc030003c03f23c03830ce00c340332000c000f10c03430f2
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 20696559217
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf320c3c8330d03c34033200fc4300d000c000f0003c4030d
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc33ce0300c003f3f03830ce0cfc80ff23c038f0ce
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 2 3 2 0xc0), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 1560559217
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0300c03030030c03f2000c000f100c3430ce
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 14360559217
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc30ce0300c030300c3400cd000c03030003c403f2
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 2200559217
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7f4fff100123feb114004d7fac454c6e3fd7ea400069ec91d4c6e000fea531bd7f5fa90000000ca06375007fae88dd5fafeba000e0ffa7e000000000602375000018000395fe9f80000006c91d
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4e9ec8cb4c6f5fe94fc004806c8cb0263fd3eecc0007f58e270262000eecd31b8ffa53f0000f64920c003ff4f67e0000364920c098807fd5e0001a7fce0800380036160263faff57931b800050f
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1fafc03fd7fa1ff55fd47faff4fd3d801b00018000), (unpackWindows 4 3 5 0x4c6e04c40048000), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 1304575297
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf70f10cf733d3333ccc00c0cf0f3c00f1
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2333bcce0fcb3f2cff4ffdfff4ff2
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 3864575297
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf43fd0cf733d3cf7ccc03c7cf000c0cf033330f1
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33b00f3fcbff2333bc320fc80323ff7ffd30cb3f2
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 10264575297
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec03cc32f0c83f203c433d00c0cf033303fd
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 16664575297
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf43fd0cf733d3cf7ccc03c7cf000c0cf033330f1
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec0fcff2ffc8ccef0c83f23ff7ffd30cb3f2
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 20504575297
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff43f233380f100c0cf0333033d
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 3864575497
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf43fd0cf733d3cf7cfc03c7cf000c0cf033f30f1
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bc0f3fcbff2333bc320fcb0323ff7ffd30cb3f2
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 15384575497
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf7c3103c4cfc00c0cf0f3c3cfc
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef33bffdfcf43fd3ff43f2
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 16664575497
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc320fc8cce03c433d00c0cf033f03fd
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 20504575497
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff43f233380f100c0cf033f033d
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 23064575497
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff43f233380f100c0cf033f033d
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 88599257
noncomputable def c1141tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca0411a5e779b88d100000a0411a00779b80000000060291a00001800468000103011a5dd79b8
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22ebcef440088eeebd100223bcef4411a000c8ad00013bb8a04000006c89d000177322763488003bd1
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61792897) c1141tll c1141tlr
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x233bba8cc0088eeea330022ebba8ce3488000a330001775dd180005e777460022000e8cc11a00055a2000eebb9858003ceee616000e000d858000006538200017714e0a3458000616000e3bb985811a0077746
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2364488657) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x179deeeb80779de6ebcc779ceee75dc3bb80018000), (unpackWindows 4 3 5 0x4691a440088000), c1141t⟩
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tll.values = true := by
  decide +kernel
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tlr.values = true := by
  decide +kernel
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61792897) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2364488657) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 88599297
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf733d3cf70f100c300c03c433d
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c003330cccecfc8ff2ffcbcce
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 88599457
noncomputable def c1143tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33031300f0c33c33cf0c3f0000c0c0f0333c0cff0
noncomputable def c1143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc73cf10cfc400f10ccc40f310fcc730f1
noncomputable def c1143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1143tll c1143tlr
noncomputable def c1143trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce0cc383f0e303380cf2cffc40c3d00cf403f2
noncomputable def c1143trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30c3f030c30ccfce0f338c3ce03f383303
noncomputable def c1143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1143trl c1143trr
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1143t⟩
theorem c1143tll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tll.values = true := by
  decide +kernel
theorem c1143tlr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlr.values = true := by
  decide +kernel
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1143tll c1143tlr (by decide +kernel) c1143tll_closed c1143tlr_closed
theorem c1143trl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trl.values = true := by
  decide +kernel
theorem c1143trr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trr.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1143trl c1143trr (by decide +kernel) c1143trl_closed c1143trr_closed
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 88599497
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x98f2ccd90026ccd7364000660e99d00015cc0a04000006e99d9d96000f28413b66b9ac00000000ca0413b000058c00000000602cb4000018004ed9666b000003330281
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26ccc2cec009d730b3b00019ae613a76580004030026000ecec003d73071604ec01e58b8003800371600000194e080006605382000eccc1c58000659984e
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2641583321) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x335ce59900f35cd599ad73066603cb00018000), (unpackWindows 4 3 5 0x4ec004e7658000), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2641583321) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 152599217
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf4cf20cf733d3cf703d30f40f100c3031c3c7c3d
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fcce300fc03ffcbc0e0fcb3f23fc8cce
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 1560599217
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccc3f30ccce3fcbff2f3383f23cf7f3d0cf403003c70f1ccf73f2
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 14360599217
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd3cf7f3d03f70f10cf7c3000c0c3003c733d
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccc3f30f03fffc8cce0fcb3f23fcbcce
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 728599237
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf4f33dfccf7f0f1f03c4f0f100cf7f0ccfc030f0ccf00300030c00c3c0303c03000f1
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f30cfccf3f30c3ccf3cefcf3bf0f3fc33bf3f20c33803f23fcf7ff3d3cfc833ce
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 728599277
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032ccf4f3dfcf70f100c3c0c03c433d
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3333bcce33ccff2f0c83f2cfcbff2
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 728599337
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cf43f2333bc0c00c000c30300f1
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 728599457
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30fc8ccef33833d3cf7c3100c3c3c03c7f3d
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 728599477
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3f2333833d00c3c3c03c7c32
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 728599537
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccfce33cc3f20fc433d333bffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 728599577
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fc8cce03c4030f0f033d
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 792599217
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfcce0fc8ccef0cc33d3cf40f100c3c31f0f7f3d
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 15000599217
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f23338cf30cf4cfd00c3c3003c7cfd
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 88639277
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c30ce0030c03f2fc0c800f20c038303200cf40032003c4003000030030c000f4f032
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 88639297
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c30ce0000c00c3003c4033d000c0000c00c3003f2
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 88639457
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40f133c4ff130c433100c003c0cf0f31
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333383ce3f38f0e03c83f230380ce
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 88639497
noncomputable def c1160tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11963a33111b66b9ab0001001ba33111b0079ab000000000602cb40000180446c000163111b6599ab0
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x222ccd73640888f2ccd902223cd7364000332cca1000001ba674000658e99d8d96000f284000572cca1
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1160tll c1160tlr
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2235cb2cec0888f2cb3b0222ccb2cec00031d34038d96000100c0000dd34030222000ecec003b32c76600119ae59180038f2c766446c01e58b8000006538200019664e08003800371600119665918003d72c766
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36732886233) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x66b9cb3201e6b9ab3351e6b9638037572c66583cb00018000), (unpackWindows 5 3 5 0x223602231b2c0040000), c1160t⟩
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tll.values = true := by
  decide +kernel
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36732886233) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 1560639217
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3cfce0fc8cce030c0f10fc40f000c03300fc033d
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 8216639217
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033ff0e0fcbc0e333833d0cc80f100c033030f4cf2
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 21016639217
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cf4f3d0cc83f100c03f003c4c3d
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3bfce030ccce3fcbc0efc3bcce
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 728639237
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f0c0cc40f1c3c33f000c3030ccc0c0c
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccce0f38fce0fc8c0e00f433d03c8f0e
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 728639277
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cbc03d00cf7c0320cc3000f1000c0f00cfc030c03d
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf30f33c3cff0f3cc03830cefc0c8c0f200fc830f3
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 728639457
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03cc3f2ffc433d333bf3103c4f3c00c0c3cf0c7cf1
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part195
