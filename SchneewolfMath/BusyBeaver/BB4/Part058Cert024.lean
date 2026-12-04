import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2819M : Machine 4 := unpackMachine4 21819517587
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0ff83f233f8ffe30f40310fc4cfc0003c003ff0c32
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 21822717207
noncomputable def c2820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfe3ff80ff0fc4c3d0003c0000c4c32
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2820t⟩
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  decide +kernel
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 23041917227
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031f00c4f0ccfc330003130033c00c0000300003c00030cc
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fcf3f2fcfc800ff00fc833f2cc0f43032cc0cb33f2
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 23105917247
noncomputable def c2822tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30320c0f7303d300f40031c00c7c03d3c33030cccc330c00c00000f000f0033f0cc
noncomputable def c2822tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ffc03fcc0fffc30f30c33c30c00fffcfcb33f23cfcbc3f2c0fc8c3f20cfc830c3
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2822t⟩
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822tl.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822tr.values = true := by
  decide +kernel
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 23169917247
noncomputable def c2823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc320fc8cc300c703d0003c003330c3d
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2823t⟩
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  decide +kernel
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 23297917247
noncomputable def c2824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cb30320c0f4c03df00f7303d000c430ccfc330f00c00000f000fc033c031
noncomputable def c2824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc0ff300fcf0c3fc30fc03f0c30cf3f2fcfcbf0f2cc3c8f0f200fcb30c3
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2824t⟩
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tl.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tr.values = true := by
  decide +kernel
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 23745917247
noncomputable def c2825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d0c0f40031f00c4c03dfc03030cc00000f0003c033f0cc
noncomputable def c2825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff03ff30f33c3cff0f33cfcbf3f20c0cb303200fc830f3
noncomputable def c2825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c2825tl c2825tr
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2825t⟩
theorem c2825tl_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825tl.values = true := by
  decide +kernel
theorem c2825tr_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825tr.values = true := by
  decide +kernel
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c2825tl c2825tr (by decide +kernel) c2825tl_closed c2825tr_closed
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 24065917247
noncomputable def c2826tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc00f3033cc3cf3030cc00000f00003f00f0cc
noncomputable def c2826tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fd0c0f400fd303f4c03d3ff30003103cc7c03d
noncomputable def c2826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2826tll c2826tlr
noncomputable def c2826trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff20c0c803f20cfc8cffd30ff7c3fd03ff7cffd
noncomputable def c2826trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3ff33ffccf3f33c3cc03f30cfcc0ff3
noncomputable def c2826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c2826trl c2826trr
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2826t⟩
theorem c2826tll_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tll.values = true := by
  decide +kernel
theorem c2826tlr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tlr.values = true := by
  decide +kernel
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2826tll c2826tlr (by decide +kernel) c2826tll_closed c2826tlr_closed
theorem c2826trl_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826trl.values = true := by
  decide +kernel
theorem c2826trr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826trr.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c2826trl c2826trr (by decide +kernel) c2826trl_closed c2826trr_closed
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 24257917247
noncomputable def c2827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fcc0ff0fcb3fd30c8cf330f4031c0f4ccc0003c003f330fd
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2827t⟩
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  decide +kernel
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 23045117267
noncomputable def c2828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2c0c4c3df0f4cccf3300cc0003c00c330031
noncomputable def c2828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffff380ffc3fc3cecf3800e3fcbff2c038fce
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2828t⟩
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tl.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tr.values = true := by
  decide +kernel
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 23048317267
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803f2c00c4303dcc0f4f0ccfc33030cc00000f000cc3300031
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0fff003800ffc03fcf3f2fcfc833f230fcbc3f2ccfc8c00e
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 23067517267
noncomputable def c2830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f2c0380310003c003330c3d
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2830t⟩
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  decide +kernel
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 23080317267
noncomputable def c2831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7fcc00c7ccc0003c003330fcc
noncomputable def c2831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbffd30cbcfd30f7c3d33f4ffd
noncomputable def c2831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2831tll c2831tlr
noncomputable def c2831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecffb03ecfc8ff2ffcb0fe
noncomputable def c2831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2831trl c2831trr
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2831t⟩
theorem c2831tll_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tll.values = true := by
  decide +kernel
theorem c2831tlr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tlr.values = true := by
  decide +kernel
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2831tll c2831tlr (by decide +kernel) c2831tll_closed c2831tlr_closed
theorem c2831trl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831trl.values = true := by
  decide +kernel
theorem c2831trr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831trr.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2831trl c2831trr (by decide +kernel) c2831trl_closed c2831trr_closed
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 23083517267
noncomputable def c2832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbc32f0f4c320fc8031c0c4ccc0003c00f330c3d
noncomputable def c2832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff80ffc3fc3fecff8cfec0fbc3ef3f8ffe
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2832t⟩
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  decide +kernel
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 23096317267
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4ff130f4cfd3f300310003c003330cf1
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcffbffe03ff0fe0fcb03ef0fbcfe
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 23105917287
noncomputable def c2834tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f43032000c7c0310c0f7f00c0c330f0000000300003c033f0cc
noncomputable def c2834tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc0fff000cc03ff00fc03f23cfc8f0f20c3cb30f2fc3cbf3f2
noncomputable def c2834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2834tl c2834tr
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2834t⟩
theorem c2834tl_closed : every (GhostNGram.checkLocal c2834M c2834S 2) c2834tl.values = true := by
  decide +kernel
theorem c2834tr_closed : every (GhostNGram.checkLocal c2834M c2834S 2) c2834tr.values = true := by
  decide +kernel
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 2) c2834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2834tl c2834tr (by decide +kernel) c2834tl_closed c2834tr_closed
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 23169917287
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30320c3c8303d000c70031cc0f430cccc330f00c00000f000fc033f0cc
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fff03ffc03ff000cc03f003ffc3f23cfc803f23c3cbf0f2c0fcbf3f2
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 23297917287
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cb30f2cc0f700310c0f43032fc33030cccc330f00c00000f000fc0300031
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03ffc0fff00ffc003300fc00ff0000cf3f2fcfcb03f2fc3c803f2f0fcb0003
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 23425917287
noncomputable def c2837t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc00ff0c3c803f2f000c00310c0f4f00c00000f0000c3303032
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2837t⟩
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837t.values = true := by
  decide +kernel
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 23745917287
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f430cc000c4f00c0000330003c003f00c
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff0f3300ffc0330c0c830f200fc8f0f3
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 2) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 2) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 2) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 23873917287
noncomputable def c2839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c800310c0f7303dfc03030cc00000f0003c033f0cc
noncomputable def c2839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff03ffc033300ffc03f00fc8f3f2cc3c8f0f2fc3cbf3f2
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2839t⟩
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 2) c2839tl.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 2) c2839tr.values = true := by
  decide +kernel
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 2) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 23937917287
noncomputable def c2840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cb30f20c0f7303d0c0c830ccfc330f00c00000f000fc0300031
noncomputable def c2840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc0fffc0ccc03ff00ffc033cc0ccf3f2fc3c803f2fcfc8f033
noncomputable def c2840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2840tl c2840tr
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2840t⟩
theorem c2840tl_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840tl.values = true := by
  decide +kernel
theorem c2840tr_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840tr.values = true := by
  decide +kernel
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2840tl c2840tr (by decide +kernel) c2840tl_closed c2840tr_closed
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 24065917287
noncomputable def c2841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf43f3d000c430cc0f330303d3cc30ffc03c030f0c000000f0003cf00ff0c
noncomputable def c2841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fcc33ff3fccc03f33cffc0f3f33cc03f20c3c83cf2f00cfc3f3
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2841t⟩
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841tl.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841tr.values = true := by
  decide +kernel
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 24193917287
noncomputable def c2842t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff00ccc03ffc3c830f23c3c803f20c0f430cc000c4f00c00000f000fc0303032
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2842t⟩
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842t.values = true := by
  decide +kernel
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 23041917327
noncomputable def c2843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f203fcc3230f4f3d3cc830c3333f000003c00f300031
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2843t⟩
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  decide +kernel
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 23105917347
noncomputable def c2844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f2030cc320cf4f3d3cc80310c30cccf300000f003f000030c3d
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2844t⟩
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  decide +kernel
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 23169917347
noncomputable def c2845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fc80c330c833d3cf4f3200f4ccc00c7f000003c00f300c3d
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2845t⟩
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  decide +kernel
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 23297917347
noncomputable def c2846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ccc00c403df300c0c0003c00fc00f0c
noncomputable def c2846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff030c03f0cfc0f23cf4c323cc83f2
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2846t⟩
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tl.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tr.values = true := by
  decide +kernel
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 23425917347
noncomputable def c2847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fc80c330c833d3cf4f3200c7cc033303000003c00fc00c3d
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2847t⟩
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  decide +kernel
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 23489917347
noncomputable def c2848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331fc30ccc00c7cc00003c00fc03c0c
noncomputable def c2848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f2030cf320cf4f3d30c8cf2
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2848t⟩
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tl.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tr.values = true := by
  decide +kernel
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 23553917347
noncomputable def c2849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f2030c3323cf4c323cc8c3d33300313300000f003f00f30033d
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2849t⟩
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  decide +kernel
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 23617917347
noncomputable def c2850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc303030c3f230c8f32000c33d00c4c3df300000f003f003330f3d
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2850t⟩
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  decide +kernel
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 23745917347
noncomputable def c2851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0c3333cc00003c00fc00c0c
noncomputable def c2851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f203ccc3230f433d3cf4f32
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2851t⟩
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tl.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tr.values = true := by
  decide +kernel
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 23809917347
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff3cc8f3d30c83f230f4ccc00c7f000003c00f30033d
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 24065917347
noncomputable def c2853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f33fccfc30cccf3303c0ff03f000003c00f303c0c
noncomputable def c2853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fccf20fc8ff23cf4c320cc4c3d0cf4f32
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2853t⟩
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tl.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tr.values = true := by
  decide +kernel
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 24193917347
noncomputable def c2854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff3cc8f3d30c83f230f4ccc00c7f000003c00f30033d
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2854t⟩
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  decide +kernel
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 24257917347
noncomputable def c2855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ccc3f33cc00003c00fc03fc0
noncomputable def c2855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f30fccf320cf4f3d30c83f2
noncomputable def c2855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2855tl c2855tr
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2855t⟩
theorem c2855tl_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tl.values = true := by
  decide +kernel
theorem c2855tr_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tr.values = true := by
  decide +kernel
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2855tl c2855tr (by decide +kernel) c2855tl_closed c2855tr_closed
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 23048317367
noncomputable def c2856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc0c40f1c3c7ccc0003c003330031
noncomputable def c2856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffcc38f0e03fcc0e0fcb3f23fc830e
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2856t⟩
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tl.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tr.values = true := by
  decide +kernel
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 23061117367
noncomputable def c2857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e03fcf323cf4c320fc8ccc00c7f000003c00f300c3d
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2857t⟩
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  decide +kernel
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 23064317367
noncomputable def c2858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e03fcf323cf4c320fc8ccc00c7f000003c00f300c3d
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2858t⟩
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  decide +kernel
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 23080317367
noncomputable def c2859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f4c3df0f7cfd33c4031f0c4ccc0003c003f30ff1
noncomputable def c2859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3ffbcfe0ffbc3ef0c83f20cfbffe
noncomputable def c2859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2859tl c2859tr
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2859t⟩
theorem c2859tl_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859tl.values = true := by
  decide +kernel
theorem c2859tr_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859tr.values = true := by
  decide +kernel
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2859tl c2859tr (by decide +kernel) c2859tl_closed c2859tr_closed
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 23083517367
noncomputable def c2860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fcbc3d30cbc3233300310003c00f030c3d
noncomputable def c2860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe03fccfff3f83fef0f833e33f8ffe
noncomputable def c2860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2860tl c2860tr
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2860t⟩
theorem c2860tl_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tl.values = true := by
  decide +kernel
theorem c2860tr_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tr.values = true := by
  decide +kernel
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2860tl c2860tr (by decide +kernel) c2860tl_closed c2860tr_closed
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 23099517367
noncomputable def c2861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0c3333cc00003c00fc00c0c
noncomputable def c2861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e0cf80f23cf4c323cc83f2
noncomputable def c2861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2861tl c2861tr
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2861t⟩
theorem c2861tl_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tl.values = true := by
  decide +kernel
theorem c2861tr_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tr.values = true := by
  decide +kernel
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2861tl c2861tr (by decide +kernel) c2861tl_closed c2861tr_closed
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 23041917387
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0c3333cc00003c00fc00c0c
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0f23cf4c323cc83f2
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 23045117427
noncomputable def c2863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df3f0031c0c40fcc3f0c3c0003c00f0f0cfc
noncomputable def c2863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffff380ffc3fc3cecf38ff20fcb3f2ffc8fce
noncomputable def c2863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2863tl c2863tr
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2863t⟩
theorem c2863tl_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863tl.values = true := by
  decide +kernel
theorem c2863tr_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863tr.values = true := by
  decide +kernel
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2863tl c2863tr (by decide +kernel) c2863tl_closed c2863tr_closed
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 23054717427
noncomputable def c2864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c4c3df0f4cfc0003c00f0f3cfc
noncomputable def c2864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcfce3fcbff20f3bfce
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2864t⟩
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tl.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tr.values = true := by
  decide +kernel
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 23061117427
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc40c313fcf030fc0f3f0f3c0fcf03f00000000f00003c00f03c
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff0f3fc03ce003fc30ff0c0c83f323c0f43f3d3fcf403f2
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 23077117427
noncomputable def c2866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcffe0fc83fefffbc3d00c4c3d33f0000f003c3cf3f0c32
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2866t⟩
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  decide +kernel
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 23080317427
noncomputable def c2867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd00c4c3df0f7cfc3ff3c3c0003c0033f3ffc
noncomputable def c2867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffefff83f2fff4c320ff80ff
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2867t⟩
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tl.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tr.values = true := by
  decide +kernel
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 23083517427
noncomputable def c2868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3230f7c3d30c8cfc0003c00f0f0031
noncomputable def c2868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33fc3fef0f8cfef3f8ffe
noncomputable def c2868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2868tl c2868tr
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2868t⟩
theorem c2868tl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tl.values = true := by
  decide +kernel
theorem c2868tr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tr.values = true := by
  decide +kernel
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2868tl c2868tr (by decide +kernel) c2868tl_closed c2868tr_closed
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 23086717427
noncomputable def c2869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff3ff83f20ffbffef0f403130f7c3c0003c0033f0c32
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2869t⟩
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  decide +kernel
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 23093117427
noncomputable def c2870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff80ff0fc8ff2f0f4c3233c83fe
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2870t⟩
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tl.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tr.values = true := by
  decide +kernel
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 23099517427
noncomputable def c2871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff3ffc00c4cfc0003c00f0f3cfc
noncomputable def c2871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe30c83f20ffbffe
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2871t⟩
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tl.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tr.values = true := by
  decide +kernel
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 23045117447
noncomputable def c2872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccff30c83f20f3803130f40fc0003c0033f3c3d
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2872t⟩
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  decide +kernel
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 23054717447
noncomputable def c2873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff33fcc320fc83ce00c4c3d0003c0033f3c3d
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2873t⟩
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  decide +kernel
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 23061117447
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4cfc3ff0031fc03cc00003c000c03fc0
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3ce03fccff30c8f32fcf7cfdfff43f2
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 23077117447
noncomputable def c2875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff33fcc320fc83fe00c4c3d0003c0033f3c3d
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2875t⟩
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  decide +kernel
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 23080317447
noncomputable def c2876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f4ffc0003c0033f0031
noncomputable def c2876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3fefff4c320fc80ff
noncomputable def c2876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2876tl c2876tr
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2876t⟩
theorem c2876tl_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tl.values = true := by
  decide +kernel
theorem c2876tr_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tr.values = true := by
  decide +kernel
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2876tl c2876tr (by decide +kernel) c2876tl_closed c2876tr_closed
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 23083517447
noncomputable def c2877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f4c32f0c80310003c0033f0c3d
noncomputable def c2877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe33fbcfe0ffbffe
noncomputable def c2877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2877tl c2877tr
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2877t⟩
theorem c2877tl_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877tl.values = true := by
  decide +kernel
theorem c2877tr_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877tr.values = true := by
  decide +kernel
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2877tl c2877tr (by decide +kernel) c2877tl_closed c2877tr_closed
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 23086717447
noncomputable def c2878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff33fcc320fc83fe00c4c3d0003c0033f3c3d
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2878t⟩
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  decide +kernel
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 23093117447
noncomputable def c2879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7c3d33f433100c7c3130f4ffcf3f03fcf0f0000f0003c033f3ffc
noncomputable def c2879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe03ffcff0ff83f23fcbc32fff4c3233c8ffe
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2879t⟩
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tl.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tr.values = true := by
  decide +kernel
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 23099517447
noncomputable def c2880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03fccff0fcbffd30c83fef0f403130f4cfc0003c003ff3cfd
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2880t⟩
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  decide +kernel
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 23045117467
noncomputable def c2881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4c32f0c703130c4c3df3f30fc33f3c00000300003f0031
noncomputable def c2881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03fcfceff3b0ff0f38c0ef038ff20fcb3f2ffcb3ce
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2881t⟩
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tl.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tr.values = true := by
  decide +kernel
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 23048317467
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7c0310c0f7f0fc00000f0000c3f00031
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fff00e003fff3f2cc0c803f23cfc8f00e
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 23061117467
noncomputable def c2883tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff00c3cf0f3f000003c000c03cc0
noncomputable def c2883tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00c4c3df0f4ffcfcf0cfcf3f3ffc
noncomputable def c2883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2883tll c2883tlr
noncomputable def c2883trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fcbf3230cbc323cc8cf2
noncomputable def c2883trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcfcefc3bcce0f3bfce
noncomputable def c2883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2883trl c2883trr
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2883t⟩
theorem c2883tll_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tll.values = true := by
  decide +kernel
theorem c2883tlr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tlr.values = true := by
  decide +kernel
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2883tll c2883tlr (by decide +kernel) c2883tll_closed c2883tlr_closed
theorem c2883trl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883trl.values = true := by
  decide +kernel
theorem c2883trr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883trr.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2883trl c2883trr (by decide +kernel) c2883trl_closed c2883trr_closed
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 23064317467
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f2f0380310003c0033f0c3d
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 23077117467
noncomputable def c2885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcffef0f83fefff8c3230f7c3df3f0000f000cfc00c43f2
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2885t⟩
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  decide +kernel
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 23080317467
noncomputable def c2886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd30cbcfdf0f4cfd3ff4031f0c4cfc0003c003ff0c3d
noncomputable def c2886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffefffbcfe0fcbc3e0ff80ff
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2886t⟩
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  decide +kernel
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 23083517467
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f4c32f0c80310003c0033f0c3d
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe33fbcfe0ffbffe
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 23093117467
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f2f0f80310003c0033f0c3d
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 23096317467
noncomputable def c2889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffff80fff0f8c320fcbcfe33f403130f4cfc0003c003ff0ffd
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2889t⟩
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  decide +kernel
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 23099517467
noncomputable def c2890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3ffbffef3fbc3e33f83fe30c803130f4cfc0003c003ff03f2
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2890t⟩
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  decide +kernel
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 23080317487
noncomputable def c2891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7c3d33f7cfd3ff00310003c0033f0c3d
noncomputable def c2891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbc3f0fc8cfe0ff80ff
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2891t⟩
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tl.values = true := by
  decide +kernel
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tr.values = true := by
  decide +kernel
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 23083517487
noncomputable def c2892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f4c32f0c80310003c0033f0c3d
noncomputable def c2892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33fcffe33fbcfe0ffbffe
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2892t⟩
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tl.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tr.values = true := by
  decide +kernel
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 23086717487
noncomputable def c2893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f233fbc3f00c4c3d0003c0033f0c32
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2893t⟩
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  decide +kernel
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 23093117487
noncomputable def c2894tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc00ff033fc3cff030fc00000f00003f00f0fc
noncomputable def c2894tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe00fc833f20ffc8303d3fff0003103cc43032
noncomputable def c2894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2894tll c2894tlr
noncomputable def c2894trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3fff8f03ffc0fc0ffe00ff833fe3cff83ffe
noncomputable def c2894trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf3ff3c3fff0ff0cffff3ff
noncomputable def c2894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c2894trl c2894trr
noncomputable def c2894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2894tl c2894tr
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2894t⟩
theorem c2894tll_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tll.values = true := by
  decide +kernel
theorem c2894tlr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tlr.values = true := by
  decide +kernel
theorem c2894tl_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2894tll c2894tlr (by decide +kernel) c2894tll_closed c2894tlr_closed
theorem c2894trl_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894trl.values = true := by
  decide +kernel
theorem c2894trr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894trr.values = true := by
  decide +kernel
theorem c2894tr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c2894trl c2894trr (by decide +kernel) c2894trl_closed c2894trr_closed
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2894tl c2894tr (by decide +kernel) c2894tl_closed c2894tr_closed
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 23099517487
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff03ffcff3ff8cfe0ffbc3f30c803130f4cfc0003c003ff03f2
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 23102717487
noncomputable def c2896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fccfe3ff80ff30c803130f4cfc0003c003ff03f2
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2896t⟩
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  decide +kernel
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 23041917527
noncomputable def c2897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c0003c000f00cfc
noncomputable def c2897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f23fc8c3200c433130f4cf2
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2897t⟩
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tl.values = true := by
  decide +kernel
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tr.values = true := by
  decide +kernel
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 23169917547
noncomputable def c2898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0ff0ff4c320fc803130f4cfc0003c003ff00fd
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2898t⟩
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  decide +kernel
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 23297917547
noncomputable def c2899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30c83f20f0c03130f4cfc0003c003ff03fd
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2899t⟩
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  decide +kernel
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 23425917547
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3fc033f3f000003c000c03cc0
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f20f0cc3230f4f3d0ff4f32
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 23489917547
noncomputable def c2901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ffc00c433133f3cfc0003c00f0f0ffc
noncomputable def c2901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc83c303fccf20ff4ffd30c83f2
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2901t⟩
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  decide +kernel
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 23553917547
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc033f0ffc3303cc00003c00fc00fc0
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f2030c3c330c83320cf4f3d0ff4f32
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 23617917547
noncomputable def c2903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f0ffc00c7cc00003c00fc03fc0
noncomputable def c2903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3030f0c3f20ff4c323cc8003
noncomputable def c2903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2903tl c2903tr
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2903t⟩
theorem c2903tl_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tl.values = true := by
  decide +kernel
theorem c2903tr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tr.values = true := by
  decide +kernel
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2903tl c2903tr (by decide +kernel) c2903tl_closed c2903tr_closed
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 23745917547
noncomputable def c2904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc3fd30c83f23ff00310003c0033f0c3d
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2904t⟩
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  decide +kernel
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 23809917547
noncomputable def c2905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0fc8ffd30c83f333f403130f4cfc0003c003ff03fd
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2905t⟩
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  decide +kernel
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 24065917547
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ffcfff0031f0f0cfc0003c000f03cfc
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff20fcc0ff30c8cf233f43fd3ff43f2
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 24193917547
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc3fd30c83f23ff00310003c0033f0c3d
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 24257917547
noncomputable def c2908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc3fd30c83f23ff00310003c0033f0c3d
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2908t⟩
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  decide +kernel
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 23045117567
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc320fc83ce33f00310003c0003f0c3d
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 23054717567
noncomputable def c2910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f20f380310003c0033f0c3d
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2910t⟩
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  decide +kernel
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 23061117567
noncomputable def c2911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f20f38c3230f4f3d3cc8ffcff00cfcfc00000f000300f300031
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2911t⟩
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  decide +kernel
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 23077117567
noncomputable def c2912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c83f20ff80310003c0033f0c3d
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2912t⟩
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  decide +kernel
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 23080317567
noncomputable def c2913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f23ff4c320ff803130f4cfc0003c003ff0cfd
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2913t⟩
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  decide +kernel
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 23083517567
noncomputable def c2914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f4c32f0c80310003c0033f0c3d
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe33fbcfe0ffbffe
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2914t⟩
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 23086717567
noncomputable def c2915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f20ff80ff00c4c3d0003c0033f0c32
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2915t⟩
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  decide +kernel
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 23093117567
noncomputable def c2916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f83fe3ff83f230f4c3233c8ff2
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2916t⟩
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  decide +kernel
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  decide +kernel
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 23099517567
noncomputable def c2917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc320fc83fe3ff00310003c0033f0c3d
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2917t⟩
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  decide +kernel
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 23041917587
noncomputable def c2918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc320fc80ff3ff00310003c0033f0c3d
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2918t⟩
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  decide +kernel
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 24385917247
noncomputable def c2919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fcc3d30c80c303300310003c00003003d
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2919t⟩
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  decide +kernel
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 24385917447
noncomputable def c2920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc320f0c0310003c0003f0c3d
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2920t⟩
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  decide +kernel
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 24520317207
noncomputable def c2921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fc00e03380c300f4c3d0003c0000c4c32
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2921t⟩
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  decide +kernel
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 24523517207
noncomputable def c2922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fc0ce30c800e030c03d30f7c000000c0000c4032
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2922t⟩
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  decide +kernel
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 24526717207
noncomputable def c2923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0f0c03f000c00e03380c300c803d30f7c000000c0000c4c32
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2923t⟩
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  decide +kernel
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 24533117207
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fcf323cf4c32033bcc000c43000003c00fc00c3d
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 24552317207
noncomputable def c2925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0cc3d0003c0000c4c32
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2925t⟩
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  decide +kernel
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 24555517207
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33fbc3230fbc3e30f7c3d0003c0000c4c32
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0c0ff0ff8ffefff8cff
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 24558717207
noncomputable def c2927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f83c330fcc3d0003c0000c4c32
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2927t⟩
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  decide +kernel
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 24705917207
noncomputable def c2928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fcc3230f4f3d3ccbcc0ff003000003c00fc00031
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2928t⟩
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  decide +kernel
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 24769917247
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f40f31f00f4fccc00000f0003c3300031
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc03c3003fcf0c30ccf430320cfc8fcc3
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 2) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 2) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 2) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 24769917447
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3df3f7c310cc4c3df3f3ffc0003c00f0f0031
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3fc83c330cbc3233c80ff
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 24833917207
noncomputable def c2931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4fc0ff00cc00003c00fc03cc0
noncomputable def c2931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0c30f0c3320cf4f3d30c8f32
noncomputable def c2931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2931tl c2931tr
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2931t⟩
theorem c2931tl_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tl.values = true := by
  decide +kernel
theorem c2931tr_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tr.values = true := by
  decide +kernel
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2931tl c2931tr (by decide +kernel) c2931tl_closed c2931tr_closed
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 25025917247
noncomputable def c2932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f73fd30f7031c0f7c3dff33ccc3f33c0c0003c003330031
noncomputable def c2932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcff3ffcc3f333cfcf3cfcf0ff
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2932t⟩
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tl.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tr.values = true := by
  decide +kernel
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 25025917447
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fcfffd30c80fff0f403130f4cfc0003c003ff3cfd
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 25160317207
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf338fcef03b3fd30c8ccef0f703d30f40310003c00c0c70fd
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcff3ffcc3f333cfcf3cfcf0ff
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 25163517207
noncomputable def c2935tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb03d30f7c3d00c70310000c00f00003d
noncomputable def c2935tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce3338c0e30c800ec03bc0e
noncomputable def c2935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2935tll c2935tlr
noncomputable def c2935trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f333cfcf30fcc0f3cf38fceff3b0f3
noncomputable def c2935trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffffcc0ffc3ffcff
noncomputable def c2935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2935trl c2935trr
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2935t⟩
theorem c2935tll_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tll.values = true := by
  decide +kernel
theorem c2935tlr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tlr.values = true := by
  decide +kernel
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2935tll c2935tlr (by decide +kernel) c2935tll_closed c2935tlr_closed
theorem c2935trl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935trl.values = true := by
  decide +kernel
theorem c2935trr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935trr.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2935trl c2935trr (by decide +kernel) c2935trl_closed c2935trr_closed
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 25166717207
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cccf33f38ccef33bfce30c8c3df0f40310003c00c0c7c0e
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03fcff30fcf3f3ffcf0ff
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 25192317207
noncomputable def c2937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fcccfe3ff80fffff7c3df3f40310003c0030f4c32
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2937t⟩
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  decide +kernel
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 25195517207
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe30cbc32f0f8c3d0003c0000c7c3d
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbffe0fcccff
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 25198717207
noncomputable def c2939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff3ff8c3233f80310003c0030f43f3
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2939t⟩
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  decide +kernel
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 25345917247
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff4c0fdf03f7c03d000c40f310c0f43fcc3cf300fcc3c33000003c0000fc00cf30ffcc
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0ffccfff33cfcc03f30cfcc0ff30ffc830320cfc8cffdf0ff40ffdf3ff4f0f3
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 25345917447
noncomputable def c2941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7cfdf0c433130f7cfcfff03c00003c00f0f0031
noncomputable def c2941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3fc83f330cbc3233c80ff
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2941t⟩
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tl.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tr.values = true := by
  decide +kernel
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 25345917547
noncomputable def c2942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c7c3c0003c000f03cfc
noncomputable def c2942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fccf233f4ffd30c8ff2
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2942t⟩
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tl.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tr.values = true := by
  decide +kernel
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 25416317207
noncomputable def c2943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f33fccfce30c8cce33cc3fd30f70fd0fc4000f000031c0f73fd
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2943t⟩
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  decide +kernel
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 25419517207
noncomputable def c2944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338c32003b00e3ff7ffdf0f43fdcff4032
noncomputable def c2944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2944tll c2944tlr
noncomputable def c2944trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0f3c3cccf3cf38fce333bcce0f3bfce
noncomputable def c2944trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3fcfff303ffcff
noncomputable def c2944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2944trl c2944trr
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2944t⟩
theorem c2944tll_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tll.values = true := by
  decide +kernel
theorem c2944tlr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tlr.values = true := by
  decide +kernel
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2944tll c2944tlr (by decide +kernel) c2944tll_closed c2944tlr_closed
theorem c2944trl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944trl.values = true := by
  decide +kernel
theorem c2944trr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944trr.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2944trl c2944trr (by decide +kernel) c2944trl_closed c2944trr_closed
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 25448317207
noncomputable def c2945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f333f8ffe03ffffdf0f7cfd0fc4000f00003130f4c32
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2945t⟩
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  decide +kernel
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 25451517207
noncomputable def c2946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8c32f0cbc3e0fc4c3d0003c0000c7c3d
noncomputable def c2946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbffe0fcccff
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2946t⟩
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tl.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tr.values = true := by
  decide +kernel
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 25473917227
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd71e000b2d40000002281000a000b2d4fae0002b643c74016795231d0059e548eb8000ad923188b35d4c01e22cd7530f188b35d4cd72c00014200000000100015a00004038f68000100000e2cd749007d0059e54
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x231d0b359f301f42cd67ccf1d0b359f33eb80166afc0000b3548300000166a5e3ae0059abf3c639ace3a8003e6b38ea01e39ace3a8002800068a8eb80029f6400066a9382d71e0001aaa318e6b38ea
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1077499963353) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xb22cd40010000), (unpackWindows 12 3 5 0x8eb87d7231d1e3a01f518c4f1880f1d71e001c0028000), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 2) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 2) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 2) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1077499963353) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 25473917327
noncomputable def c2948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f20fccc3230f4f3d3cc8fcc0c30cccf300000f003f00ff00031
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2948t⟩
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  decide +kernel
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 25473917347
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ccc3f33cc00003c00fc03fc0
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f30fccf320cf4f3d30c83f2
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 25473917387
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ccc3f33cc00003c00fc03fc0
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f30cfc3f23cf4c323cc80f3
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 25473917427
noncomputable def c2951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff3ffc00c4cfc0003c00f0f3cfc
noncomputable def c2951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff30c83f20fcccff
noncomputable def c2951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2951tl c2951tr
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2951t⟩
theorem c2951tl_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tl.values = true := by
  decide +kernel
theorem c2951tr_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tr.values = true := by
  decide +kernel
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2951tl c2951tr (by decide +kernel) c2951tl_closed c2951tr_closed
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 25473917447
noncomputable def c2952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f330c83f203ffcfd30f7c3d3ff0000f000cfc00c7ffd
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2952t⟩
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  decide +kernel
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 25473917487
noncomputable def c2953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f230f4c323ff0000f000cfc00c43f3
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2953t⟩
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  decide +kernel
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 25473917527
noncomputable def c2954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c2954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcff20fcccf20cc4c3d30c83f2
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2954t⟩
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tl.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tr.values = true := by
  decide +kernel
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 25473917547
noncomputable def c2955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc3fd30c83f23ff00310003c0033f0c3d
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2955t⟩
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  decide +kernel
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 25473917587
noncomputable def c2956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc320fc83f33ff00310003c0033f0c3d
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2956t⟩
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  decide +kernel
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
