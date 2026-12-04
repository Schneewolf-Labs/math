import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part157
noncomputable def c928M : Machine 4 := unpackMachine4 23967388817
noncomputable def c928tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d33340f10fc4c0d0fc0ff000c0cf0f3c3ff0
noncomputable def c928tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33b3f2c03b30eccc80f23f37fcdc0cb0f2
noncomputable def c928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c928tll c928tlr
noncomputable def c928trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc33f0cc333cf38fce333bcce0f3bfce
noncomputable def c928trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcffffcfc3f33cfcf33fcc33f
noncomputable def c928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c928trl c928trr
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c928t⟩
theorem c928tll_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tll.values = true := by
  decide +kernel
theorem c928tlr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tlr.values = true := by
  decide +kernel
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c928tll c928tlr (by decide +kernel) c928tll_closed c928tlr_closed
theorem c928trl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trl.values = true := by
  decide +kernel
theorem c928trr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trr.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c928trl c928trr (by decide +kernel) c928trl_closed c928trr_closed
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 1055388977
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f340cc03c4cf000c00f03fc03f1
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf330f3b3ce30cf30e033b3f2cccb0f2c03b0ce
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 1055388997
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd3034f0d33340cc03c4cf000c00f03fc03f1
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf330f3b3ce30cf30e033b3f2cccb0f2c03b0ce
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 1055389177
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff003f0cf000c00f00fc00f1
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333ccf3cec3383ce30cf00ecc383f2cccb0f2cfc80ce
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 1055389197
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff003f0cf000c00f00fc00f1
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330fccc330f3b3ce0ccf30e033b3f2cccb0f2c03b0ce
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 1183388817
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f370323c34ccd0f340f10fc43f000c0cf03fc0c0d
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf330f3b3ce30cf30e033b3f203cb0f2c03b0ce
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 1247388817
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cc0cec3cb3f20f3b0323c343cd03c403033c0ff03037332
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 101788897
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00c3cdcf3703203c70f100c0cf03030c0d
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 165788897
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4c0c00c0cf0f3c0031
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3fbfcd0f373cd3f37032
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 229788897
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c0dcfc70f10fc4ff13030cf0f3c00f000c0c30c3c00f1
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb003c0fb03200f80feff373cd3f37ccdc334ccd0f34032
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 293788897
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003cf3703203fb0f13034c0c00c0cf003c43cd
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 421788897
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0030f3703200f80f13034cf000c0c3030300cd
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 485788897
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c4c0c00c0cf0f3c0c31
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3fbfcd0f373cd3f37032
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 741788897
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303300f80fecf370cd0f3703230340f1c3c4cf000c0c3030300cd
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 805788897
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c4c0c00c0cf0f3c0c31
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3fbfcd0f373cd3f37032
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 933788897
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf370f13034c0c00c0cf0f3c00f1
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cc0fe3f37fcdc0cb0fe
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 1061788897
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f3703203f80f100c0cf03030c0d
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 1125788897
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c4c0c00c0cf0f3c00f1
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3fbfcd0f373cd3f37032
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 7717788997
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3703203f80f100c0cf03030c0d
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 10277788997
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb4d4d03400000f17150000000ca040006a63281000a000103400280078a046160001b40000535318000000000603185800018003960002870a8b8014ee8
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8c00145f6001c00534bc000029a9ba001c001d718054029abce01500000e0b18c000058ec630000f0b4a8c000dc2d01500a7717518c00005b6
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1205812083757) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x29a00294d4c0038000), (unpackWindows 7 3 5 0x18c6118c1518001c02a00028000), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 2) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1205812083757) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 20517788997
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c0dcfc70f10fc4ff13030cf0f3c00f000c0c30c3c00f1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f03f803ec0fb0feff373cd3f37ccdc334ccd0f37032
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 101789097
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7cf000c303033c0c3c
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0c80fec3f8fcdf0343cdcf37fcd
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 165789097
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4c3c00c0cf0f3c3031
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3fbfcd0f373cd3f37032
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 229789097
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0303fb0feff373cd3f3703230340f1c3c7cf000c0cf030f03cd
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 293789097
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf370f13034c3c00c0cf0f3c00f1
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00c0fe3f37fcdc0cb0fe
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 421789097
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030f3703203f80f100c0cf030f0c0d
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 485789097
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030f3703203f80f100c0cf030f0c0d
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 549789097
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f13034cf000c0c30f0c0c3c
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0f8c3e03fb03233343cdcf3403e
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 741789097
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3340f1c3c4c0d33c3cf000c0c30f0c0c3c
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fef0cc03ec0f80fe3f37fcdf3343cdcf37032
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 805789097
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc0fec3fbfcdcf34fcdc0c8c0d03c70f130f003033c3cf0f0c43cd
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 933789097
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3303fb0feff373cd3f3703230340f1c3c7cf000c0cf030f03cd
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 1125789097
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f13034c3c00c0c3033c00f1
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03e03fb03233343cdcf3403e
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 1189789097
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c70f13034c3c00c0cf0f3c3c3c
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f80fe3f37fcdc0cb0fe
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 7717789197
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034cfc3ff00f13fc0c3c00c033033c0f3c
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f83fe033f0f20f37032cccb3f2
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 10277789197
noncomputable def c962tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x118580006d403960aeab300e5eabaacc039606eab3118582ba6b44617aae9ad00e5e9baacc461606e9ad0002b7538a046160001ad00e58000a9c000000006000005753180000a001e281185e9ba6b4
noncomputable def c962tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadd4d034002d75340d0001a98ca04a8bd755ee80000000ca04002800040d2a2e0057ba0a8bb74dee82a2f5d37ba1185eaba6d44617a6e9b5118582ba6d42a2e0037ba0a8bb755ee8
noncomputable def c962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1204069050068) c962tll c962tlr
noncomputable def c962trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x151a6eaf3805402babce001d5d4d71800700075c6001cdd4d71805401babce00000aea6e80546abdc5d01500000e0805469bdc5d0001a9c5c5405401bdc5d01500af71740006aba9ba
noncomputable def c962trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1cdd574bc0075755d2f2a315d374bca8c000dd2f2a30dd374bc0070015d2f2a30dd557d8a8c574d5f62a3000557d8a8c000d5f6015006ea78805469ba9e22a30dd357d8a8c57555f6
noncomputable def c962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22660492238) c962trl c962trr
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 988949) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x355d02bad37406eabaab755002b5d4dba9d74d6e9a00340038000), (unpackWindows 5 3 5 0x1518001c02a00028000), c962t⟩
theorem c962tll_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tll.values = true := by
  decide +kernel
theorem c962tlr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tlr.values = true := by
  decide +kernel
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1204069050068) c962tll c962tlr (by decide +kernel) c962tll_closed c962tlr_closed
theorem c962trl_closed : every (GhostNGram.checkLocal c962M c962S 2) c962trl.values = true := by
  decide +kernel
theorem c962trr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962trr.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22660492238) c962trl c962trr (by decide +kernel) c962trl_closed c962trr_closed
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 988949) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 20517789197
noncomputable def c963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034ff1ffc43f13ff00f1c3c73f1
noncomputable def c963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c963tll c963tlr
noncomputable def c963trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3f37fcdc0c83cdc334ccdf3373cd
noncomputable def c963trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff3fe03fb0fe0ff80ff
noncomputable def c963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c963trl c963trr
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c963t⟩
theorem c963tll_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tll.values = true := by
  decide +kernel
theorem c963tlr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tlr.values = true := by
  decide +kernel
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c963tll c963tlr (by decide +kernel) c963tll_closed c963tlr_closed
theorem c963trl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trl.values = true := by
  decide +kernel
theorem c963trr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963trr.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c963trl c963trr (by decide +kernel) c963trl_closed c963trr_closed
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 1324188897
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfec03fc32cf3703230fb0f13034ccc00c0cf003c43cd
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 14124188897
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c4c0d03330cc00c0c3033c0ccc
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc3e03f803f30cbc320f373cdc0c803e
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 2604188997
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0c3f032f0c8c3e03c4c0d00c0cf033303cd
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 3884188997
noncomputable def c967tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7c3f00c33330cc00fc303f0000c030f0cc3c0c3f0
noncomputable def c967tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf34fff1fffc4300df3fc43ff103fc70ff133fc73ff1
noncomputable def c967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c967tll c967tlr
noncomputable def c967trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c8c0323c0c800f2ccf34f3cd30f37c3cd0cf37f3cd
noncomputable def c967trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30f00c3f030f30c3cc0fecc0f800fec03fbc0fe
noncomputable def c967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c967trl c967trr
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c967t⟩
theorem c967tll_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tll.values = true := by
  decide +kernel
theorem c967tlr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tlr.values = true := by
  decide +kernel
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c967tll c967tlr (by decide +kernel) c967tll_closed c967tlr_closed
theorem c967trl_closed : every (GhostNGram.checkLocal c967M c967S 2) c967trl.values = true := by
  decide +kernel
theorem c967trr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967trr.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 2) c967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c967trl c967trr (by decide +kernel) c967trl_closed c967trr_closed
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 2) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 7724188997
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c8f032330c803cd0c0343c0d300c83fcc0f33033cc0f3c00030030c030f00c33000f1
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f033f8030f0fcf83c3e0ccf800fe3ffc8fcf23cfc8ff323ccc8cf323c3c8303e
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 9004188997
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc31f30c730cc030c70c313c3c3f0f0000c030f0cc3c030cc
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c7f331003c700f10ccc73331cf0c4fc31ff0c4f331
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c969tll c969tlr
noncomputable def c969trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032f00cb33cd3cf37f3cd30f37c3cdfc03403cdc0f3433cd
noncomputable def c969trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3c030fc0c3cc30fc03f8c0fe0c0fb303e003fbc0fe
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trl.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trr.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 14124188997
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0cff032f0c8c3e03c4c0d00c0cf033303cd
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 15404188997
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0343cd33c7cf13037ccc03c7cf000c0cf033330f1
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcff0fe0cff33ff0c8c3e3f37fcdc0c80fe
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 1324189097
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130340f1c3c4cf1f3c0cfc00c303033c3cfc
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e03fb0feff370320f373cd3f37c32
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 14124189097
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3370f1f3f00f130340fcc3f0cf000c3c30f3c0cfc
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30f80fec3f8c32f0cbfcdcf34fcdc0cb03e
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 3884189197
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f3f032f0c8c3e03c4c0d00c0cf033f03cd
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 14124189197
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0fff032f0c8c3e03c4c0d00c0cf033f03cd
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 16684189197
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcd30343cdcf37cfc03c7cf000c0cf033f30f1
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcfe0fff3ff03fb0fef0c8c3ef0f8cfe
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 21804189197
noncomputable def c977tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff1003c700f103fc430fc000c030f0cc3c330fc
noncomputable def c977tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f34300d00f34fff1f3fc43ff1cffc7fff1
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c977tll c977tlr
noncomputable def c977trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f8c0323c0c8f3cdf0f3433cdccf37f3cd
noncomputable def c977trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fff03ff30fffc0fe003fb00fe303f803ff
noncomputable def c977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c977trl c977trr
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c977t⟩
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tll.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tlr.values = true := by
  decide +kernel
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977trl_closed : every (GhostNGram.checkLocal c977M c977S 2) c977trl.values = true := by
  decide +kernel
theorem c977trr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977trr.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c977trl c977trr (by decide +kernel) c977trl_closed c977trr_closed
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 2) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 23084189197
noncomputable def c978tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1b98ca073d68007bd40000000ca040e58007bd4000000006000005f73180000a001e282bd68007bd4
noncomputable def c978tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcf5a0002a780e58000a9eaf5a0002a79cba8000382000b7dcd03400000f171501500000e0bada8000382
noncomputable def c978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089677) c978tll c978tlr
noncomputable def c978trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xae7203dfbb8a8a80f7eee457203dfbbab9e80076de001c001d7180541efbace457a001db7b39e80076de
noncomputable def c978trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce7a03df6dd15e80f7db7ae7a03df6df39c9efbcf62a2a7bef3d915c9efbcf6ae727bef3d800700f7daf
noncomputable def c978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546704477934) c978trl c978trr
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32487866) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1efb01ef7dcc0038000), (unpackWindows 14 3 5 0x339ed73d457b9ce6b9ca2b92a2a003b3d6d7ad039602a00028000), c978t⟩
theorem c978tll_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tll.values = true := by
  decide +kernel
theorem c978tlr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tlr.values = true := by
  decide +kernel
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089677) c978tll c978tlr (by decide +kernel) c978tll_closed c978tlr_closed
theorem c978trl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978trl.values = true := by
  decide +kernel
theorem c978trr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978trr.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546704477934) c978trl c978trr (by decide +kernel) c978trl_closed c978trr_closed
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 2) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32487866) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 1327388817
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c7cf000c303033c00f1
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3fbfcd0f373cd3f37032
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 2607388817
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c703100c0cf0f3c0c31
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3fbfcd0f373cd3f37032
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 3887388817
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03203f8c0d00c0cf003c43cd
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 5231388817
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003303f3cdc0c80fec3c4c0d00c0cf003c43cd
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 5871388817
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c4c0d0334cf000c0c30f0c00f1
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb03330cc03e0f373cdc0cb03e
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 6191388817
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0c80fec0ccc0d00c0cf003c43cd
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 7727388837
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f3703203f80f100c0cf00030c0d
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 7727388857
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf100c4c31f0c400c00c0cf0f3c300c
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0c80fec3f8fcd30343cdcf37fcd
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 7727388937
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f3703203f80f100c0cf00030c0d
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 7727388957
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c703130c7c31003300c00c0cf0f3c0031
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0c80fec3f8fcd30343cdcf37fcd
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 7727389057
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c403c00c0cf0f3c303c
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3fbfcd0f373cd3f37032
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 7727389157
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f3703203f80f100c0cf000f0c0d
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 7727389177
noncomputable def c991tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33c33cf0c03c030f0cc3c00fc00ff0000c030f00f3c0003c
noncomputable def c991tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc83fcd300c8cc320f03403cd003c40ff10c03433cd
noncomputable def c991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c991tll c991tlr
noncomputable def c991trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffe0c03c0cfe333f8c3fe03fc800fe003c830f20f3c8c0fe
noncomputable def c991trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f30cfcf33f33cfccc3c3f0f0f03f3c0f0cc3f3f0f
noncomputable def c991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c991trl c991trr
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c991t⟩
theorem c991tll_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tll.values = true := by
  decide +kernel
theorem c991tlr_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tlr.values = true := by
  decide +kernel
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c991tll c991tlr (by decide +kernel) c991tll_closed c991tlr_closed
theorem c991trl_closed : every (GhostNGram.checkLocal c991M c991S 2) c991trl.values = true := by
  decide +kernel
theorem c991trr_closed : every (GhostNGram.checkLocal c991M c991S 2) c991trr.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c991trl c991trr (by decide +kernel) c991trl_closed c991trr_closed
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 2) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 9071388817
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd3fc7ff10fc4cf1f3c73f103c4cf0f3c00f000c3030c3c30f1
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c03c0f8032c0c80fe3f343cdcf34ccd3037c0df337fcd
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 9711388817
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d3fc43f1cfc7ff103c4cf0f3c00f000c3c30c3c30f1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c0fec0cb03ec3f8fcdff343cd3337ccdcf34032
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 10351388817
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0df3c00f100c303033c30f1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c03c0c803ecf34fcdff3703e
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 10543388817
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc00cc0303f803ec0f8003cf34c0d0f340f100c0cf0c3c7032
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 10991388817
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03f8c3300fb3cdc0cb03e33370f13034cf000c3c3003c43cd
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 11631388817
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fe000c00f30343cd00c0cf003c7032
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 11951388817
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fe000c00f30343cd00c0cf003c7032
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 12079388817
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03f30030003c00fe300c8c03e0000c03cd0c03430cd003c40030003c030f000fc40032
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 12271388817
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f34c0d03370cd33c00f100c0c30f0c30f1
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc33003f00f03f8033c0c803ec0fb033
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 12719388817
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320c03403cd0cf3400f1000c030f000fc00ff1
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03cc00f0c03c3033003f8c0fe000cc000f
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 2) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 14191388817
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0370f133c7cf133c3cf000c3030f0c00f1
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330ff03e03fb0fe3f37fcdf3343cdcf37032
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 14255388817
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3337c3103c70f1f3c303100c3c3033c0c31
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fec3f8c03ff370320f373cd3f3703e
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 14319388817
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3fc0fb3cdc0c80fe33370f13034cf000c3c3003c43cd
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 14383388817
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff003300c0fec0cb03e000c3cd3034ccd03c4030f0c0cf0c3c73cd
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 14575388817
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d3fc43f1cfc7ff103c4cf0f3c00f000c3c30c3c30f1
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc0fec0cb03ec3f8fcdff343cd3337ccdcf34032
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 14639388817
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03f8c0300fb3cdc0cb03e33370f13034cf000c3c3003c43cd
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 14703388817
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d03370cd33c00f100c0c30f0c30f1
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300c03fc0ff03ecf3703200f80fe
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 14831388817
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3fc0fb3cdc0c80fe33370f13034cf000c3c3003c43cd
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 14895388817
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f13034ccdf3c3c3100c3c3033c00f1
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe30cf032cf34fcdff3703e
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 15023388817
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34c0d3337ccdf3c00f100c3c3033c30f1
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f8c33f0cf03e3f37fcdc0c80fe
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 15215388817
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c3c3033c30f1
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cc03e0f373cdc0cb03e
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 15279388817
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3f8c33c0fb3cdc0c80fe33370f13034cf000c3c3003c43cd
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 15407388817
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03fb0feff373cd3f3703230340f1c3c7cf000c0cf0f0c43cd
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 16687388837
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe30ff0320f373cdf0c80f1c3c700c00c0cf03330c0d
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 16687388897
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1c3c70cc00c0cf00330ccc
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03fc0ffc32cf3703230c80fe
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 16687388937
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c803cd300c8300d0ff3000f10f0343ccc03c3030cc0f3c00030030c030f000c3033cc
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0f0fc333f033f8fff2003f8303f3f3c8ff323c3c8f3323f0c8c33233cc8f3f2
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 16687388957
noncomputable def c1018tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7c3f00c33330cc00fc303f0000c030f0cc3c0c3f0
noncomputable def c1018tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc34fff1fffc4300df3fc43ff103fc70ff133fc73ff1
noncomputable def c1018tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1018tll c1018tlr
noncomputable def c1018trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3433cdccf34f3cdc0f34c3cd30c37c30d00f37c3cd
noncomputable def c1018trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f303fbc0fe0c0fc00fe3c0c800f2c03cb00fe
noncomputable def c1018tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1018trl c1018trr
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1018t⟩
theorem c1018tll_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tll.values = true := by
  decide +kernel
theorem c1018tlr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tlr.values = true := by
  decide +kernel
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1018tll c1018tlr (by decide +kernel) c1018tll_closed c1018tlr_closed
theorem c1018trl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018trl.values = true := by
  decide +kernel
theorem c1018trr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018trr.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1018trl c1018trr (by decide +kernel) c1018trl_closed c1018trr_closed
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 16687389057
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c70f13034cfc00c0cf0f3c3cfc
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3fb032cf34fcdff37c32
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 16687389097
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c70f13034cfc00c0cf0f3c3cfc
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff0fe30ffc323f37fcdc0c80fe
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 16687389157
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff032f0c80fe03c4c0d00c0cf033f03cd
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 16687389197
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcd30343cdcf37cfc03c7cf000c0cf033f30f1
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f0fff3ff33fbcfef0c80fec3f8c3f
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 18031388817
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c7cf000c303033c00f1
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fef00ffcd0f373cd3f37032
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 18671388817
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34c0d3337ccdf3c00f100c3c3033c30f1
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f8c33f0cf03e3f37fcdc0c80fe
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 20527388837
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3cdc0c80fe03300f100c0cf00030c0d
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 20527388937
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f13034f0d3fc00cc00c033033c03cc
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc0fecccb0f2cfc83fe
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 20527388957
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73313cc7f3103330cc00c0cf0f3c0331
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe30fffcdc0c80fe0f373cdf3c4c0df034fcd
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 20527389057
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f3703203f80f100c0cf003f0c0d
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 20527389097
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f3703203f80f100c0cf003f0c0d
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 20527389137
noncomputable def c1030tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f03ff0003f033f0000c030f000fc00ff0
noncomputable def c1030tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf34300d00f3400f130ff00ffc33ff00ff1
noncomputable def c1030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1030tll c1030tlr
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffff33ff0ffff30ffcc0fc30ff0cffccffe30ff80ffe303f83fcd300c800fe00ff8303f
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1030t⟩
theorem c1030tll_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tll.values = true := by
  decide +kernel
theorem c1030tlr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tlr.values = true := by
  decide +kernel
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1030tll c1030tlr (by decide +kernel) c1030tll_closed c1030tlr_closed
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 20527389177
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf343fcd0c03400f103fc403cd03ff0c0fc30ff00ff0000c030f0003f0cffc
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333ffcffff303f33ff8303fcc3fc00fe303f80ff200fc833f20ffc8c3fe
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 21871388817
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0334cf1f3c4c0df3c00f100c303033c30f1
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fec3f8c03ff370320f373cd3f3403e
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 22511388817
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c3c3033c30f1
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cc03e0f373cdc0cb03e
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 23087388817
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff03203f8c0d00c0cf003c43cd
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 24751388817
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8f0d0f370323fc00f100c033033c0c0d
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0f0cc3fcfc80fe0ff8f3f
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 24879388817
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03203cc830cd0f33403cd003c403f1000c030f0033c0300d
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc303f0fcfc00ffcc00c03c333cf800fe033fb33c3
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 25199388817
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0c80fe33f8c0d00c0cf003c43cd
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 25519388817
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff8c3fe03ff800fe300c80ff2303f833cd0c03403cd003c400300c3c00ff003fc43fcd
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fff33ffc3fffccffcc3ff0cffc0fff303ff303f003fc3ff30cfcc0ff30c0ff30ff
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 124188997
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf343f13034ccd0fc03cc00c00f033c00f1
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0fe0ffb3fe3fcb03ec0c8cf20fc80fe
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 188188997
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d33343cd0f300f100c0cf00fc03f1
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c3f83fecffb03e33c83f23fc80fe
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 252188997
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d33343cd0f300f100c0cf00fc03f1
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0fe0ffb3fe3fcb03e03c8cf20fc80fe
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 444188997
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f343cc03c43f000c0cf03fc03f1
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff830303fb0fe0ff8ff2c0f83f2c3c8cf2cfcb33e
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 572188997
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f340323334c0d3c343cd03c4ff00f30cf000c00f00fc03f1
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0c0f0feccf80fe0ffb3f23fc8cf2cccb0f20fcb03e
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 636188997
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f343cc03c43f000c0cf03fc03f1
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0c3fe03fb0fecff8ff2c0f83f2c3c8cf2cfcb33e
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 764188997
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf343f13034ccd3fc03cc00c0cf00fc00f1
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf0fe0ffb3fe3fcb03ec0c8cf20fc80fe
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 892188997
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d33343cd0f300f100c0cf00fc03f1
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c3f83fecffb03e33c83f23fc80fe
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 1084188997
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff00f30cf000c00f00fc00f1
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0ccf0feccf80fe0ffb3f23fc8cf2cccb0f20fcb03e
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 1148188997
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f343cc03c43f000c0cf03fc03f1
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff833303fb0fe0ff8ff2c0f83f2c3c8cf2cfcb33e
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 1212188997
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c8ccd3034f0d0f343cc03c43f000c0cf03fc03f1
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0ccf0feccf80fe0ffb3f23fc8cf203cb0f20fcb03e
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 1276188997
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cb3320f34f0d3334fcd0fc43cc03c43f000c0cf03fc0c0d
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcf3fec3f83fe0ccf03eccfb3f233c83f23fc80fe
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 124189197
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf343f13034ccd03f03fc00c0cf00fc00f1
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0fe0ffb3fe3fcb03ec0c8cf20fc80fe
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 188189197
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f34c0d0334ccd0ff00f100c0cf00fc03f1
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0f0c0fec3f83fe3fc803e03c8cf20fcb03e
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 252189197
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d33343cd0ff00f100c0cf00fc03f1
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3f83fecffb03e33c83f23fc80fe
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 444189197
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff00ff0cf000c03300fc00f1
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0f0f0feccf80fe0ffb3f23fc8cf2cccb0f20fcb03e
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 572189197
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f370323334c0d3c343cd03c4ff00ff0cf000c00f00fc03f1
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0f0f0feccf80fe0ffb3f23fc8cf2cccb0f20fcb03e
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 636189197
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cb3320f34f0d3334fcd0fc43fc03c43f000c0cf03fc0c0d
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f0f3fec3f83fe000f03eccfb3f233c83f23fc80fe
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 828189197
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d33343cd0ff00f100c0cf00fc03f1
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3f83fecffb03e33c83f23fc80fe
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 892189197
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdc0c8c0d33343cd0ff00f100c0cf00fc03f1
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fecff8ffe03fb0fe0fc8ff2c0f8cfe
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 1084189197
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d33343cd0ff00f100c0cf00fc03f1
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3f83fecffb03e33c83f23fc80fe
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 1148189197
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d33343cd0ff00f100c0cf00fc03f1
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3f83fecffb03e33c83f23fc80fe
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 1212189197
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d33343cd0ff00f100c0cf00fc03f1
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3f83fecffb03e33c83f23fc80fe
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 1276189197
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d33343cd0ff00f100c0cf00fc03f1
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3f83fecffb03e33c83f23fc80fe
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 127388977
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34f0d33343f1cf300f130370cccc300cc3fc003003c0cf0c0303cc
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0c3fe03fb0fecffb03ec3cb3f2cccb03230c83323ccb33e
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 127389177
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f343f1cff00f130340fcc3f03f000c0cf0c0f03fc
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc30ffb3fe330f03e03f83f2c0c8cf23fcb0fe
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 16959388817
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f83c330343cd00c0cf003c7032
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 447388817
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303f83fec3cb032cccb3f23c340f13034cf000c03303fc03cd
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 575388817
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320cc83cd3c34ccd3f340f10fc4cf000c00f03fc0c0d
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0c0c30ffb3fe330f33e03fb03ec3cb3f20cfb0fe
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 639388817
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0030c0c0fec3cb3f20ffb0323c343cd03c403033c0ff03037332
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 767388977
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34fcc03c4c0d3030f0c00c0cf03fc0ccc
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0fe0ff80f3cfc803ec0cb332c3c833e
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 767389177
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcc3cdc0c80fe3ff00f100c0cf033f0c0d
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 8575388817
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323034f0d0f34ff000c033033c00f1
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe0fcccfec3cb3f203f83fe
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 11135388817
noncomputable def c1072tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4c0d3c34ff000c00f033c00f1
noncomputable def c1072tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ecfcb03e30fb3323f370320ccb0f2
noncomputable def c1072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1072tll c1072tlr
noncomputable def c1072trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe33fbcfe0ff80feccf8f3efcfb0fe
noncomputable def c1072trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c3f3fff80f333ccff3
noncomputable def c1072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1072trl c1072trr
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072tll_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tll.values = true := by
  decide +kernel
theorem c1072tlr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tlr.values = true := by
  decide +kernel
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1072tll c1072tlr (by decide +kernel) c1072tll_closed c1072tlr_closed
theorem c1072trl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072trl.values = true := by
  decide +kernel
theorem c1072trr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072trr.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1072trl c1072trr (by decide +kernel) c1072trl_closed c1072trr_closed
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 23935388817
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303ef0fb0320f34fcd0fc83f130343f000c0cf003c4ccd
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffcff333cc3f333ff3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 11199388817
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c83cdc0cb33203c4c0d00c0cf03fc0f0d
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0ff80f300f833e03f83f3
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 17599388817
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3e03f83f330343cd00c0cf003c7032
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 23999388817
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0fe0ff83f330343cd00c0cf003c7032
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part157
