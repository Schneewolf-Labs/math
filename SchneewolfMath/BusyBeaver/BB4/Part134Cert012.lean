import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c931M : Machine 4 := unpackMachine4 21377571297
noncomputable def c931tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333ff033303f000c0cf0f3c0ff0
noncomputable def c931tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08ffdfff43c13f33fcc03043fd
noncomputable def c931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c931tll c931tlr
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ffcfff0fffcfc0fff3ffc3fffcf03ffcccc33f0ccf33f3cf33f
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c931t⟩
theorem c931tll_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tll.values = true := by
  decide +kernel
theorem c931tlr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tlr.values = true := by
  decide +kernel
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c931tll c931tlr (by decide +kernel) c931tll_closed c931tlr_closed
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 21377579297
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3023ff7ffd0f07fcc03043fdf333ff03333cf000c0cf03fc0fcc
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffffffc3ff33ffcffcffc0ffcf3ffccf3330cfc33fccfc3f
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 21377595297
noncomputable def c933tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc0cccf3303f000c0cf0f3c0ff0
noncomputable def c933tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfffd0c083fdff300c10f04ffd
noncomputable def c933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c933tll c933tlr
noncomputable def c933trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fffcf03ff0ffcf3f0ccf33fccc3f3
noncomputable def c933trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16191) c933trl c933trr
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c933t⟩
theorem c933tll_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tll.values = true := by
  decide +kernel
theorem c933tlr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tlr.values = true := by
  decide +kernel
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c933tll c933tlr (by decide +kernel) c933tll_closed c933tlr_closed
theorem c933trl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933trl.values = true := by
  decide +kernel
theorem c933trr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933trr.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16191) c933trl c933trr (by decide +kernel) c933trl_closed c933trr_closed
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 21377443337
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c00c000c303030c
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc330c0803330ccf33
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 21377459357
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x8f0dfc373c1c3043c10c343013f33fcc333003003c00ccf3300c1
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff30ffff300ffc3ffccfc333ccc0333c0bf0230cfcf3
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 21377467357
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30bf0d0c080c2030430d00c0cccf330f0d
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f33cfcf3f0fcf3330cfc330ccff33
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 21377491357
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d030400d3034cccf330c0c00c000cf030001
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc33fc340020c0bc33
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 21377499357
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430d00040c100c0cccf33000d
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc33000830200ccf33
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 21377515357
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc340020c340c10f04f0dff33ccc3f300cc00c00f03330301
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f00fcc3ffcfff33f3cfc3300ccc333ccfff3
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 21377531357
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff433d3cf7f3d3333ccc00c0cf0f3c00c1
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc33fff430200ccf33
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 21377547357
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33080020c08f3d0f0433dfcf43013f33fcc333003003c00ccf3300c1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cffff3f0fcf3ffccfc333ccc0333f0bfc230cfcf3
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 21377555357
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08f3dfcf40c100c0cccf33033d
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fff3330cfc333ccccf3
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 21377571357
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf43c10c040c10cf7ccc3f300cc00c00f03333fcc
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcfcf33fcccc330c08033f0cfcf3
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 21377579357
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f4f3dfcf4cfd0f07fcc0307ccc00c0ccc3f3033d
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033fff430230cff33
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 21377595357
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0bf3d000833d03043c13cf7fcc0f30fcc33300300fc00ccf330301
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff33ffcfffcffc3f3cfc0ffffcc0f3f3ccf3330cfc33fcccc3f
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 21380643377
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff043020f07fcc0304fc1f3333f033330f000c00f00fc0fcc
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc0333c3bf0e30cff33
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 21383843377
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30e3c0bf02cf070c10f04302ff33ccc3f300cc00c00f033300c1
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fc03f30fff3ff3ccf33fcccc33fc38033f0cfff3
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 21387043377
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3b0c20c38f0e030430200c0cccf3300c2
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f33cfcf3f0fcf3330cfc330ccff33
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 21390243377
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc383f0e03c0803020cc083f0200304c3cc3cf30c0cc000c000f03c33003c1
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fffc3ff3c3ffc0fc0c3fff0fcc3f33cfccc0f30cccc3f333c3cf303f
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0x3c3300), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 2) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 21396643377
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30380c10008302f030ccc00c000c3033ccc
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc330c38f0efc3bc33
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 21403043377
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800e303bc0e030400200c0cccf330302
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc33fc3803330ccf33
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 21406243377
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0efc3830203043c10c3bccc3f300cc00c00f03333fcc
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff30ffc3ffcffcf3ffccf3330cfc33fccc03f
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 21415843377
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ef3043020cf80c100c0cccf330cc1
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 21419043377
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e3f0bfc233083c10c0bcc2ff33ccc3f300cc00c00f033300c1
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3ff3ccf33fcccc33fcf8033f0cfff3
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 21422243377
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf80c100c0cccf330302
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fff3330cfc333ccccf3
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 21428643377
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3e03043c10c0bccc3f300cc00c00f03333fcc
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f3ccff3300ccc33f0cfcf3
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 21435043377
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff8cfef3fbf3e0cf8f3e03f80c203043023f300303333cccff303c2
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcfcf33fcfc3ffccc3333cccc33fff8033f0cccf3
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 21438243377
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cfbf3e0c080c10f0433e3f33ccc0f300cc00c03f03333fcc
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff03fcf3ffcfccff30ffcf3ffcff33f0ccf3303cfc3f
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 21377443397
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc30203043c100cfccc3f300cc00c00f03333fcc
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cfcf3ffcfcff3ffcccf33ccff33f3cfc3f
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 21377459437
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cdc000400c1f0034f0fc000c3f030fc0f3f0fc
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fc33333c3cff033f000803023c0cc0c33
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 21377475437
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0fc0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0f04ccdf337ffc33f3cfc3ff00c1
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc33ff3430200cfc33
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ffcffc0fff0ff33ffcff0ff
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 21377491437
noncomputable def c962tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c962tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff0cfc0cf0f3cfcf3cfc
noncomputable def c962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c962tll c962tlr
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3fccfcf3f0ffc3300ccc33ff37ccd0f34fcd0c08f33
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c962t⟩
theorem c962tll_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tll.values = true := by
  decide +kernel
theorem c962tlr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tlr.values = true := by
  decide +kernel
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c962tll c962tlr (by decide +kernel) c962tll_closed c962tlr_closed
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 21377499437
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f3f3c33f3cf000c3c30fcc3ff0
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dfff00010304c0d
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c963tll c963tlr
noncomputable def c963trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc30200cffcd3337ccd3f34002
noncomputable def c963trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff33ccff33f3cfc3f
noncomputable def c963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c963trl c963trr
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963trl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trl.values = true := by
  decide +kernel
theorem c963trr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trr.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c963trl c963trr (by decide +kernel) c963trl_closed c963trr_closed
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 21377515437
noncomputable def c964tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c964tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc0307cfcfcf00fc33f0ffc
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c964tll c964tlr
noncomputable def c964trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0cc302f334fcdff34033
noncomputable def c964trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33ff3cfff3f0fcf3f
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c964t⟩
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tll.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tlr.values = true := by
  decide +kernel
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964trl.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964trr.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 21377571437
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x304cfd3ff3cfc0ff3ffcfcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023ff7ffd00cff33
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 21377579437
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd0f04cfdfff3cfc3ff00c1fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023ff7ffd00cff33
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 21377595437
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40c10f04ffcf3f03fcfff3f3cffc3c3cf3c0030f0c3f300fc0cfc
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffff3fffcfc3ff3fff33f0ccf3300ccffdfff430230cfcf3
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 21377459457
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30001fc3f0f3fcfcff030fc000c000f0003f0f0fc
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc334f00dfc037c00df000400c100f04300d
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ccf033fc0cc03020c008f002fc0080f02
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fcf03ffc0fc003f0fcccf0f33cfcc303f
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 5 3 2 0x3f3c3f00), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 21377467457
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302fc370020c080c100c0cfcf3f3c0d
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 21377475457
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f00cff00d00c0bf0fc000c0f0fc003073033
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 21377499457
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d0034c0df03400100c0cfcf3f00c1
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc330c0803330ccf33
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 21377515457
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdfc37ccdf0343c13034f0dfff3cfc3ff00fc00c00f033f00c1
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3fffcff33f3cfc3300ccc333ccc03f
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 21377547457
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c0bc3d3cf7f3df3f00c100c00fc33f0c3d
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33f30803330cff33
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 21377579457
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfdf0f7f3df3f7ffc0307cfc00c0cfc3ff03c1
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcfcf33fcccc330c08033f0cfcf3
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 21377595457
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdf3f4ffdfcf43c1f0f4cfdfff03fc3ff0cfc00c03f0f3f00c1
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ffffcff33f3cfc3300ccc333ccfc3f
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 21390243477
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f00cc0302fc03bf0fc000c0f0fc003073033
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 21396643477
noncomputable def c977tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3f3c03f0cfc30f3c3c00c00f000f0f3c
noncomputable def c977tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc20c08f02fc08c02fff00c10f07c02
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c977tll c977tlr
noncomputable def c977trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc03330cfc33fc3bcce303bc0e3c3bfce
noncomputable def c977trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3ff3cfff300ffc3f
noncomputable def c977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c977trl c977trr
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tll.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tlr.values = true := by
  decide +kernel
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977trl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trl.values = true := by
  decide +kernel
theorem c977trr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trr.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c977trl c977trr (by decide +kernel) c977trl_closed c977trr_closed
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 21403043477
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0c0800e30380c100c0cfcf3f0002
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 21406243477
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cce3c3bf0e30383c10c0bc0efff3cfc3ff00fc00c00f033f00c1
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3fffcff33f3cfc3300ccc333ccc03f
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 21415843477
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcc10c08c3ef007f0100c0cfcf3f00c1
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc33fcf803330ccf33
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 21419043477
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8302fc0bcc2f3f00c100c00fc33f3c02
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33fcf803330cff33
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 21435043477
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8ffe33fbc3efcfbcfe0c0bffc0307cfc00c0cfc3ff03c2
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fcff3ffcff3f33ccf33fccfc3300ccc330ccfcf3
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 21438243477
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffe33fbcfef0f83c10c0bf3efff03fc3ff0cfc00c03f0f3f00c1
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ffffcff33f3cfc3300ccc333ccfc3f
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 21377443537
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcfffccfcf330cfc333ccfff3
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 21377459557
noncomputable def c985tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf37000d30337c0cd0000400c1000c0f0fcfc3f300c1
noncomputable def c985tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00ccc302f0c080033c000803023cf37f3cd0000b0302
noncomputable def c985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c985tll c985tlr
noncomputable def c985trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf0c33330cfcc333c0cff033f00cc3033cc0cc0c33
noncomputable def c985trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03ffccccf0f3fc3cf33333f0cffc330ccccf333
noncomputable def c985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c985trl c985trr
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c985t⟩
theorem c985tll_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tll.values = true := by
  decide +kernel
theorem c985tlr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tlr.values = true := by
  decide +kernel
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c985tll c985tlr (by decide +kernel) c985tll_closed c985tlr_closed
theorem c985trl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985trl.values = true := by
  decide +kernel
theorem c985trr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985trr.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c985trl c985trr (by decide +kernel) c985trl_closed c985trr_closed
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 2) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 21377475557
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff343020f340c10f04fcd3ff0cfcf3f0ff000c03f0ffc3ffc
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfffffff3fc0ffc3fc3fff0ffcf3ffccf3330cfc33fccff3f
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 21377491557
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343cd0337ffc0304ccdf3f3f3c33f033c00c03303cf0ffc
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033ff3430230cff33
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 21377499557
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3c37f0df03400d303430d0c07ffc0007cfc00c0cfc3ff00c1
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc302ff3400200cff33
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 21377515557
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc080333f343c10f37fcdfff3cfc3ff00fc00c00f033f00c1
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 21377531557
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffcf3f0fcf3330cfc33fccc3023ff7ffd030403033f3cfc0ff4033
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 21377555557
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff43020f043fd3ff4ffcfff3cfc00c0cfc0ff00c1
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffcf3ffccf3330cfc33fccfc3f
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 21377571557
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd03043c10ff43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f3ccff3300ccc33f0cfcf3
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 21377579557
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd0c083c10ff4ffd3ff3ffc00c0cfcf3f00c1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcfffccfcf330cfc333ccfff3
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 21377595557
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc080333ff43c10ff7ffdfff03fc3ff0cfc00c03f0f3f00c1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3f3ffcff33f0ccf33f3cfc3f
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 21380643577
noncomputable def c995tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff3cfc0ff30fc00c00f003f0cfc
noncomputable def c995tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38fc2ff08302fff00c10f043c2
noncomputable def c995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c995tll c995tlr
noncomputable def c995trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf33fccfc33ff3803330cc333
noncomputable def c995trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f3fcfff3f0fcf3f
noncomputable def c995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c995trl c995trr
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c995t⟩
theorem c995tll_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tll.values = true := by
  decide +kernel
theorem c995tlr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tlr.values = true := by
  decide +kernel
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c995tll c995tlr (by decide +kernel) c995tll_closed c995tlr_closed
theorem c995trl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trl.values = true := by
  decide +kernel
theorem c995trr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trr.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c995trl c995trr (by decide +kernel) c995trl_closed c995trr_closed
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 21387043577
noncomputable def c996tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc302000080302c0c0800c1000c0f0fcfc3f300c1
noncomputable def c996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3cefcf3833cec0038c0cef033b33ce
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246530) c996tll c996tlr
noncomputable def c996trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c33330cfcc330f0cc0c330c0ccf033fc0cf0c33
noncomputable def c996trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0f3fc3ccf333ff0cc3333ccccff333
noncomputable def c996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c996trl c996trr
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c996t⟩
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tll.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tlr.values = true := by
  decide +kernel
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246530) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996trl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trl.values = true := by
  decide +kernel
theorem c996trr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996trr.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c996trl c996trr (by decide +kernel) c996trl_closed c996trr_closed
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 21396643577
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf38ccef3380c203043020338ffc33f3cfc3cf00300cc033cfcf3ffc
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcfcf33fcfc3ffccc3333cccc33ff38033f0cccf3
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 21403043577
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3bf0ef03800e303830e000bffc0307cfc00c0cfc3ff0302
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc0333f3bfce30cff33
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 21406243577
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f3bfce0f083c10c083cefff3cfc3ff00fc00c00f033f00c1
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 21412643577
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffcf3f0fcf3330cfc33fccfffe0ff8ffe030403033f3cfc0c08033
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 21419043577
noncomputable def c1001tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302fff00c1f00bcfc00c00fc33f0ffc
noncomputable def c1001tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbc3ef3083c2ff0bf3e
noncomputable def c1001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1001tll c1001tlr
noncomputable def c1001trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf33fccfc33fff803330cc333
noncomputable def c1001trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3fcfff330fcf3f
noncomputable def c1001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1001trl c1001trr
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1001t⟩
theorem c1001tll_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tll.values = true := by
  decide +kernel
theorem c1001tlr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tlr.values = true := by
  decide +kernel
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1001tll c1001tlr (by decide +kernel) c1001tll_closed c1001tlr_closed
theorem c1001trl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001trl.values = true := by
  decide +kernel
theorem c1001trr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001trr.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1001trl c1001trr (by decide +kernel) c1001trl_closed c1001trr_closed
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 21422243577
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc333ff83c20ffbffe0304ffcfff3cfc00c0cfc0ff0302
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3ffcf33fcff330cccf3333cfff3
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 21428643577
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbffe0f083c10c083fefff03fc3ff0cfc00c03f0f3f00c1
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3fcfff3fcfff3333cc33330cfc333ccfcf3
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 21435043577
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff80330f083fe3ffbffc0307cfc00c0cfc3ff0302
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcfccf3f3ccf33f0cc333fcccff3
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 21438243577
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfffe00cc3fe0c083c23ff80c13ff3ffcf3f00300fc0cfc0ff03c1
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3ffcffcff3fcfcf30fcff330cccf3333cfff3
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 21377443597
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3303043c10c083fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf33ccff330fcff3f
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 22657451237
noncomputable def c1007tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f8e3def7b0063801b2b22f8e00037b0be3801bdec2f8e0def7b04df001b38b137c0dece2c00000000602f8e00001804df000038b137c3dece2c
noncomputable def c1007tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4df001bd9c409b8d8bc45026ef62f11537c00036710000000c804000325bc250638f7b2b2000c0d92e6c0030f64b9b009b800bc45
noncomputable def c1007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106851912392) c1007tll c1007tlr
noncomputable def c1007trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1564920c09bbdec9620000cab25880000c8648300000190c0809b806c9624df0f7bd9c400c0d956710030f6559c409b8dec962
noncomputable def c1007trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12f64b77d3788dec5d74de2f7b175c0048d92ddf026ef6562cc004b2acbcb026e000e24c0048064b9b026e36562cd378806c5d7
noncomputable def c1007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338016531855) c1007trl c1007trr
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338970666609) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1eca8d957b243649ef78def00decab1ef60dec00d801900018000), (unpackWindows 5 3 5 0x26f8003004dc0048000), c1007t⟩
theorem c1007tll_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tll.values = true := by
  decide +kernel
theorem c1007tlr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tlr.values = true := by
  decide +kernel
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106851912392) c1007tll c1007tlr (by decide +kernel) c1007tll_closed c1007tlr_closed
theorem c1007trl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trl.values = true := by
  decide +kernel
theorem c1007trr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trr.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338016531855) c1007trl c1007trr (by decide +kernel) c1007trl_closed c1007trr_closed
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338970666609) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 22657451257
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f0008f0cdfc3370001000c3c00c003040302
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 22657451277
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f0ccccf0f3fc0cf30333c0cc0c3300c0bf0cdc000800c1000c3c00c3c337c033
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 22657451297
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ccf033c0c0bc302c00ccf0cdfc33400c1000c3c00cc03040302
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f3fc0ff3333fccccf0f33f0cffc33030cf0c33f30cc3333
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 22657451337
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333730c03040cd003300c00c0c30f0c030c
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc330c0803330ccf33
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 22657451377
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x230080cd3337ccd0c3330c00c000cc0300c1
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffcf300fcc3ff0ccf330c0803330cff33
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 22657451537
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03043c10ff00fcc3f33fcc0f0ff0ffc3cf000c0cf00fc333c
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cffcd0f34fcd0c08f33
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 22657451577
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x308cc23337ccd0c0b33c030703c00c003c0cf00cd
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3cfc3f0cfcf33fccfc3300ccc330ccccf3
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 22657459217
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f0008f0cdfc33400c1000c30001f00340302
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 22660667217
noncomputable def c1016tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32010001686f096b8e006d6d8ae3836b5b62b8e35ad6d8063836da70018e35b69c000000000602b8e0000180063801da702b8e00036d8
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d7000038b800c0ed3b710030db4edc400000643024d7001b6dc535c0dadb71026a3b2f0f409ab6cbc3d4d70000edc535c35adb71
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41473326141) c1016tll c1016tlr
noncomputable def c1016trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13b4120c00c0ed0e6e0030db439b80000c86483026a36da18809ab5b68624d7036db8b935c35b6e2e026a01da1880005a76862
noncomputable def c1016trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26adb4df6c0048ed0dd70012db4375c09a8ed37db4d5e01d973d3578db65cf026a000de4c0048064a9b001369dab0d357b5b65cf
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158161807) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330366606894) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d3b35b61b6c01d9b698ed36da03b41ad68dad00da01900018000), (unpackWindows 5 3 5 0x26b8003004d40048000), c1016t⟩
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tll.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlr.values = true := by
  decide +kernel
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41473326141) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trl.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trr.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158161807) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330366606894) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 22676667217
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03bccd0c0800e03040cd00c0c30f0c0ccd
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc33cc3803330ccf33
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 22692667217
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30302f0c0bf0cdf0334f0cd00c0b00c1003373030000c030300030700cd
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f3fc0fff3330cccf33333c3cfcc333f0cc0c33c00fbc03ec30cffc33
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 22708667217
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303eff343020f34ccdf334fcd0304ff0ffc3cf000c0cf00fc03c1
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cc3fe03fb0fecff8f33
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 22657491257
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0c0b0c10334ccd3c33f0c00c03300c300c1
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffcf300fcc3ff0ccf33fc0803330cff33
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 22657491277
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30bccd0c080c2fc300c100c030c3c30ccd
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f33cfcf3f0fcf3330cfc330ccff33
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 22657491297
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccd3f334c0cd3c3340ccd0cc3000c1000c003300ccc00cc1
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccff303ffc0ff333f3c3ccccf3030cc3333303ccfcf3
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 22657491337
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3c33f0c0307c0c00c000c303030c
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc330c0803330ccf33
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 22657491357
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d00040c1003430c3c30c0c00c000cf033f0c
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc33f3340020c0bc33
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 22657491397
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc080cd3337ccd3c33f0c00c03300c300c1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00fcc3ff0fff3330cfc333ccfcf3
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 22657491437
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f340c13cf3f3c3334ff0ffc0cf000c0330f3c033c
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033ff3430230cff33
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 22657491477
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30233080cd3337ccd3cf3f3c00c03300cf00c1
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ccff3300ccc33f0cfcf3
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 22657491497
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08ccdf337f3c00c033c3cf00c1
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fff3330cfc333ccccf3
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 22657491537
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03043c13ff3cfc0ff3ffc03f0f3cfcf03f000c00f00cf0cfc
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cc3023f37fcd00cff33
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 22657491557
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03040cd3334f3c00c03300cf3f3c
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 22657491597
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff343020f34ccdf334fcd0f07f3c030433c00c03303cf00cd
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff03fcf3ffcfccff30ffcf3ffcff33f0ccf3303cfc3f
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 22657499217
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430d3c37f0d0034c0d00c00010307c0d
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc33000830200ccf33
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 22657515217
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330c0803330ccccd00c00c10337ccd
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcf33ccff3333cfc3f
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 22657531257
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd30080fd03070c133f7f0cc007c0c00c0c0c3c33301
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfc03ffccfcf330fcc33f0cff020c08f0200ccf33
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 22657531277
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302f3f70020c080c100c3c0cfc30cfd
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 22657531297
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f00cff0fd00c0800c1000c3f00c3c3f73033
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 22657531337
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f7c0c00c000c3033f0c
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 22657531397
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc080fd33f7cfd3c33f0c00c0c0cf0300c1
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00fcc3ff0fff3330cfc333ccfcf3
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 22657531477
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c080fd33f7cfd3cf3f3c00c0c3cf0f00c1
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33f30803330cff33
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 22657531537
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40c13ff3ffc0f04cfcf3f3c3c00c03f0fcf03fc
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033fff430230cff33
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 22657531597
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f43c133f43fdfff3cfc3ff3f3c00c3c3c33f00c1
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ffffcff33f3cfc3300ccc333ccfc3f
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 22692747217
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc0fff03e030cc33333c3f7f0fd000c3f030003040302
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
