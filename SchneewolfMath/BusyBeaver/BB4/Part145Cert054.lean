import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c4537M : Machine 4 := unpackMachine4 1100708477
noncomputable def c4537tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca069768007d64d52e001f5900569df3d642b5a001f591ad68007d6400000000600002800050c000af81f492ed68007d64
noncomputable def c4537tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1baa00f9bf1a5da03e5ba754b80f96e9000af9e5ba5ad680f96e9000003be05405680f96e92b5a03e5ba6ed680f96e9
noncomputable def c4537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68063873) c4537tll c4537tlr
noncomputable def c4537trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ea8001f8fa97d0000a1ed538000287805d1df0a1e000077c0e09add0000a1e6ea80000e0afaa0000382a7280000e0aedd0000a1e
noncomputable def c4537trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5d1df3cd3bb74001f34e97d0007cd3d538001f34cadd0007cd32b7403be9380003e07483000a001deadadd0007cd3
noncomputable def c4537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801549253058) c4537trl c4537trr
noncomputable def c4537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c4537tl c4537tr
noncomputable def c4537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xef99df001def81c0038000), (unpackWindows 15 3 5 0x1aa7297d5dba6b7456e805d6a976ea94bb6ed6b5ad2b5a02b40028000), c4537t⟩
theorem c4537tll_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537tll.values = true := by
  decide +kernel
theorem c4537tlr_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537tlr.values = true := by
  decide +kernel
theorem c4537tl_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68063873) c4537tll c4537tlr (by decide +kernel) c4537tll_closed c4537tlr_closed
theorem c4537trl_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537trl.values = true := by
  decide +kernel
theorem c4537trr_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537trr.values = true := by
  decide +kernel
theorem c4537tr_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801549253058) c4537trl c4537trr (by decide +kernel) c4537trl_closed c4537trr_closed
theorem c4537t_closed : every (GhostNGram.checkLocal c4537M c4537S 2) c4537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c4537tl c4537tr (by decide +kernel) c4537tl_closed c4537tr_closed
noncomputable def c4537 : VerifiedNonhalting4 := ⟨c4537M,
  GhostNGram.check_neverHalts c4537M c4537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4537t_closed)⟩
noncomputable def c4538M : Machine 4 := unpackMachine4 1110308477
noncomputable def c4538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd0f34fcc03c43f13030f0c00c0c303cc0ccc
noncomputable def c4538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf0cecf380f3cfcb00e0ccb332c3cb30e
noncomputable def c4538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4538tl c4538tr
noncomputable def c4538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4538t⟩
theorem c4538tl_closed : every (GhostNGram.checkLocal c4538M c4538S 1) c4538tl.values = true := by
  decide +kernel
theorem c4538tr_closed : every (GhostNGram.checkLocal c4538M c4538S 1) c4538tr.values = true := by
  decide +kernel
theorem c4538t_closed : every (GhostNGram.checkLocal c4538M c4538S 1) c4538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4538tl c4538tr (by decide +kernel) c4538tl_closed c4538tr_closed
noncomputable def c4538 : VerifiedNonhalting4 := ⟨c4538M,
  GhostNGram.check_neverHalts c4538M c4538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4538t_closed)⟩
noncomputable def c4539M : Machine 4 := unpackMachine4 1113508477
noncomputable def c4539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4f3103c40313330fcc30c4c0cf3c3ff03cc003030c3c30fcc0f0c
noncomputable def c4539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0f333cf0ce0c3b30ecf3b3f2cccb0f2c0c8ccd0f34fcd0ccb00e
noncomputable def c4539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4539tl c4539tr
noncomputable def c4539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4539t⟩
theorem c4539tl_closed : every (GhostNGram.checkLocal c4539M c4539S 1) c4539tl.values = true := by
  decide +kernel
theorem c4539tr_closed : every (GhostNGram.checkLocal c4539M c4539S 1) c4539tr.values = true := by
  decide +kernel
theorem c4539t_closed : every (GhostNGram.checkLocal c4539M c4539S 1) c4539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4539tl c4539tr (by decide +kernel) c4539tl_closed c4539tr_closed
noncomputable def c4539 : VerifiedNonhalting4 := ⟨c4539M,
  GhostNGram.check_neverHalts c4539M c4539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4539t_closed)⟩
noncomputable def c4540M : Machine 4 := unpackMachine4 1119908477
noncomputable def c4540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320cc83f103343cd3330fcc00c0c0c3c300f1
noncomputable def c4540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccc333ccc0f3cc3b0cec3cb3f2c03b3ce
noncomputable def c4540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4540tl c4540tr
noncomputable def c4540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4540t⟩
theorem c4540tl_closed : every (GhostNGram.checkLocal c4540M c4540S 1) c4540tl.values = true := by
  decide +kernel
theorem c4540tr_closed : every (GhostNGram.checkLocal c4540M c4540S 1) c4540tr.values = true := by
  decide +kernel
theorem c4540t_closed : every (GhostNGram.checkLocal c4540M c4540S 1) c4540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4540tl c4540tr (by decide +kernel) c4540tl_closed c4540tr_closed
noncomputable def c4540 : VerifiedNonhalting4 := ⟨c4540M,
  GhostNGram.check_neverHalts c4540M c4540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4540t_closed)⟩
noncomputable def c4541M : Machine 4 := unpackMachine4 1129508477
noncomputable def c4541tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8da60000a06d388007b34b562001ecd2d58800050c00000000602d328000180000a0001430002b5c7b24
noncomputable def c4541tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2daa03b62e636a80038b92da603b62e400000ed7150000e3a4a04b6980037158da6000dc54b6a80038b9
noncomputable def c4541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4541tll c4541tlr
noncomputable def c4541trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16c76ba67a71b000099eac6c000267ab1500003822daa03b5d1636a80ed74501540000e080001dae382
noncomputable def c4541trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb562001daac00035c7483000a001daae71b1daead69c6c01bab3ab1b006eace016c76bab5ab1b1daead6
noncomputable def c4541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24428079822) c4541trl c4541trr
noncomputable def c4541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433771034809) c4541tl c4541tr
noncomputable def c4541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xed700ed6b8e001c0018000), (unpackWindows 11 3 5 0x158da71b00b68daa5b5636996d3b56369c40028000), c4541t⟩
theorem c4541tll_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541tll.values = true := by
  decide +kernel
theorem c4541tlr_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541tlr.values = true := by
  decide +kernel
theorem c4541tl_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4541tll c4541tlr (by decide +kernel) c4541tll_closed c4541tlr_closed
theorem c4541trl_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541trl.values = true := by
  decide +kernel
theorem c4541trr_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541trr.values = true := by
  decide +kernel
theorem c4541tr_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24428079822) c4541trl c4541trr (by decide +kernel) c4541trl_closed c4541trr_closed
theorem c4541t_closed : every (GhostNGram.checkLocal c4541M c4541S 2) c4541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433771034809) c4541tl c4541tr (by decide +kernel) c4541tl_closed c4541tr_closed
noncomputable def c4541 : VerifiedNonhalting4 := ⟨c4541M,
  GhostNGram.check_neverHalts c4541M c4541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4541t_closed)⟩
noncomputable def c4542M : Machine 4 := unpackMachine4 1142308477
noncomputable def c4542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdc0c8fcc03c43f13030f0c00c0cf03fc0ccc
noncomputable def c4542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3fe03cccf3c0fb33ecccb0f2cfcb0fe
noncomputable def c4542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4542tl c4542tr
noncomputable def c4542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4542t⟩
theorem c4542tl_closed : every (GhostNGram.checkLocal c4542M c4542S 1) c4542tl.values = true := by
  decide +kernel
theorem c4542tr_closed : every (GhostNGram.checkLocal c4542M c4542S 1) c4542tr.values = true := by
  decide +kernel
theorem c4542t_closed : every (GhostNGram.checkLocal c4542M c4542S 1) c4542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4542tl c4542tr (by decide +kernel) c4542tl_closed c4542tr_closed
noncomputable def c4542 : VerifiedNonhalting4 := ⟨c4542M,
  GhostNGram.check_neverHalts c4542M c4542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4542t_closed)⟩
noncomputable def c4543M : Machine 4 := unpackMachine4 1145508477
noncomputable def c4543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30f0c00c0c0cf033f0c
noncomputable def c4543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0334ccdf334ff133c7cf10fc7ff1
noncomputable def c4543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4543tll c4543tlr
noncomputable def c4543trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ecfcb03e0cfb332ff370320ccb0f2
noncomputable def c4543trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3fcfb0fecff8cf3
noncomputable def c4543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4543trl c4543trr
noncomputable def c4543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4543tl c4543tr
noncomputable def c4543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4543t⟩
theorem c4543tll_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543tll.values = true := by
  decide +kernel
theorem c4543tlr_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543tlr.values = true := by
  decide +kernel
theorem c4543tl_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4543tll c4543tlr (by decide +kernel) c4543tll_closed c4543tlr_closed
theorem c4543trl_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543trl.values = true := by
  decide +kernel
theorem c4543trr_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543trr.values = true := by
  decide +kernel
theorem c4543tr_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4543trl c4543trr (by decide +kernel) c4543trl_closed c4543trr_closed
theorem c4543t_closed : every (GhostNGram.checkLocal c4543M c4543S 1) c4543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4543tl c4543tr (by decide +kernel) c4543tl_closed c4543tr_closed
noncomputable def c4543 : VerifiedNonhalting4 := ⟨c4543M,
  GhostNGram.check_neverHalts c4543M c4543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4543t_closed)⟩
noncomputable def c4544M : Machine 4 := unpackMachine4 1151908477
noncomputable def c4544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc83f10f370323330fcc00c0c0c3c300f1
noncomputable def c4544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff80f333cf33ec3cb3f2c0fb0fe
noncomputable def c4544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4544tl c4544tr
noncomputable def c4544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4544t⟩
theorem c4544tl_closed : every (GhostNGram.checkLocal c4544M c4544S 1) c4544tl.values = true := by
  decide +kernel
theorem c4544tr_closed : every (GhostNGram.checkLocal c4544M c4544S 1) c4544tr.values = true := by
  decide +kernel
theorem c4544t_closed : every (GhostNGram.checkLocal c4544M c4544S 1) c4544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4544tl c4544tr (by decide +kernel) c4544tl_closed c4544tr_closed
noncomputable def c4544 : VerifiedNonhalting4 := ⟨c4544M,
  GhostNGram.check_neverHalts c4544M c4544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4544t_closed)⟩
noncomputable def c4545M : Machine 4 := unpackMachine4 1091116477
noncomputable def c4545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3c3cb3f20ccc3cdc0c8f0c00c0c0c03c7332
noncomputable def c4545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4545t⟩
theorem c4545t_closed : every (GhostNGram.checkLocal c4545M c4545S 1) c4545t.values = true := by
  decide +kernel
noncomputable def c4545 : VerifiedNonhalting4 := ⟨c4545M,
  GhostNGram.check_neverHalts c4545M c4545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4545t_closed)⟩
noncomputable def c4546M : Machine 4 := unpackMachine4 1103932477
noncomputable def c4546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333cf3fdc0cb00e03c70f100c0c0c33303fd
noncomputable def c4546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4546t⟩
theorem c4546t_closed : every (GhostNGram.checkLocal c4546M c4546S 1) c4546t.values = true := by
  decide +kernel
noncomputable def c4546 : VerifiedNonhalting4 := ⟨c4546M,
  GhostNGram.check_neverHalts c4546M c4546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4546t_closed)⟩
noncomputable def c4547M : Machine 4 := unpackMachine4 1135932477
noncomputable def c4547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cf0320ff73fdc0fb0f103f4ccc00c0c0c03c70fd
noncomputable def c4547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4547t⟩
theorem c4547t_closed : every (GhostNGram.checkLocal c4547M c4547S 1) c4547t.values = true := by
  decide +kernel
noncomputable def c4547 : VerifiedNonhalting4 := ⟨c4547M,
  GhostNGram.check_neverHalts c4547M c4547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4547t_closed)⟩
noncomputable def c4548M : Machine 4 := unpackMachine4 1091140477
noncomputable def c4548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fff43fd3ff703233f40f1f0f4c0c00c3c30f0c7cfd
noncomputable def c4548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4548t⟩
theorem c4548t_closed : every (GhostNGram.checkLocal c4548M c4548S 1) c4548t.values = true := by
  decide +kernel
noncomputable def c4548 : VerifiedNonhalting4 := ⟨c4548M,
  GhostNGram.check_neverHalts c4548M c4548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4548t_closed)⟩
noncomputable def c4549M : Machine 4 := unpackMachine4 3651156477
noncomputable def c4549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333ccf3303f0320ff73fd30cc0fdc3c703dc0c403030c0c0c03c70fd
noncomputable def c4549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4549t⟩
theorem c4549t_closed : every (GhostNGram.checkLocal c4549M c4549S 1) c4549t.values = true := by
  decide +kernel
noncomputable def c4549 : VerifiedNonhalting4 := ⟨c4549M,
  GhostNGram.check_neverHalts c4549M c4549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4549t_closed)⟩
noncomputable def c4550M : Machine 4 := unpackMachine4 6211156477
noncomputable def c4550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333f03200cccf3c3c43fd00c0c0c03c73fd
noncomputable def c4550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4550t⟩
theorem c4550t_closed : every (GhostNGram.checkLocal c4550M c4550S 1) c4550t.values = true := by
  decide +kernel
noncomputable def c4550 : VerifiedNonhalting4 := ⟨c4550M,
  GhostNGram.check_neverHalts c4550M c4550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4550t_closed)⟩
noncomputable def c4551M : Machine 4 := unpackMachine4 10051156477
noncomputable def c4551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03233cc33d00c0c0c03c43fd
noncomputable def c4551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4551t⟩
theorem c4551t_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551t.values = true := by
  decide +kernel
noncomputable def c4551 : VerifiedNonhalting4 := ⟨c4551M,
  GhostNGram.check_neverHalts c4551M c4551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4551t_closed)⟩
noncomputable def c4552M : Machine 4 := unpackMachine4 12611156477
noncomputable def c4552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf33cf3f200ccff3ccc83fdc0c8f0c00c0c0c03c70f2
noncomputable def c4552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4552t⟩
theorem c4552t_closed : every (GhostNGram.checkLocal c4552M c4552S 1) c4552t.values = true := by
  decide +kernel
noncomputable def c4552 : VerifiedNonhalting4 := ⟨c4552M,
  GhostNGram.check_neverHalts c4552M c4552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4552t_closed)⟩
noncomputable def c4553M : Machine 4 := unpackMachine4 15171156477
noncomputable def c4553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc0c8cf3f3cc3fd3ff7c0c00c0c0c03c7ffd
noncomputable def c4553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4553t⟩
theorem c4553t_closed : every (GhostNGram.checkLocal c4553M c4553S 1) c4553t.values = true := by
  decide +kernel
noncomputable def c4553 : VerifiedNonhalting4 := ⟨c4553M,
  GhostNGram.check_neverHalts c4553M c4553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4553t_closed)⟩
noncomputable def c4554M : Machine 4 := unpackMachine4 16451156477
noncomputable def c4554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c3100c3c3030300f1
noncomputable def c4554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fccf3fff7032f0cfcf3
noncomputable def c4554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4554tl c4554tr
noncomputable def c4554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4554t⟩
theorem c4554tl_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554tl.values = true := by
  decide +kernel
theorem c4554tr_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554tr.values = true := by
  decide +kernel
theorem c4554t_closed : every (GhostNGram.checkLocal c4554M c4554S 1) c4554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4554tl c4554tr (by decide +kernel) c4554tl_closed c4554tr_closed
noncomputable def c4554 : VerifiedNonhalting4 := ⟨c4554M,
  GhostNGram.check_neverHalts c4554M c4554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4554t_closed)⟩
noncomputable def c4555M : Machine 4 := unpackMachine4 19011156477
noncomputable def c4555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff33cf032f0cfcf33ff7cfd0ff40f100c0c0c33f7ffd
noncomputable def c4555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4555t⟩
theorem c4555t_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555t.values = true := by
  decide +kernel
noncomputable def c4555 : VerifiedNonhalting4 := ⟨c4555M,
  GhostNGram.check_neverHalts c4555M c4555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4555t_closed)⟩
noncomputable def c4556M : Machine 4 := unpackMachine4 22851156477
noncomputable def c4556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcffc0c8cf303c403030303fd
noncomputable def c4556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4556t⟩
theorem c4556t_closed : every (GhostNGram.checkLocal c4556M c4556S 1) c4556t.values = true := by
  decide +kernel
noncomputable def c4556 : VerifiedNonhalting4 := ⟨c4556M,
  GhostNGram.check_neverHalts c4556M c4556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4556t_closed)⟩
noncomputable def c4557M : Machine 4 := unpackMachine4 1097588477
noncomputable def c4557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffdc03f403fdc0ff400f103fc433cc000c0300c0ff33003d
noncomputable def c4557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcccfce0c3cc33f333fc8c0ce303c8c3f203fc8c3ce
noncomputable def c4557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4557tl c4557tr
noncomputable def c4557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4557t⟩
theorem c4557tl_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557tl.values = true := by
  decide +kernel
theorem c4557tr_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557tr.values = true := by
  decide +kernel
theorem c4557t_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4557tl c4557tr (by decide +kernel) c4557tl_closed c4557tr_closed
noncomputable def c4557 : VerifiedNonhalting4 := ⟨c4557M,
  GhostNGram.check_neverHalts c4557M c4557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4557t_closed)⟩
noncomputable def c4558M : Machine 4 := unpackMachine4 1100788477
noncomputable def c4558tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e0a92b80f96e9d52403e6fc6ed680f96e9000003be255ad680f96e995da03e5ba4000000328195da001f59292b8007d646b5a001f5900000000180000a0001430002be27d24bb5a001f59000044e9281
noncomputable def c4558tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa4b8001f34eedd0007cd395f4001f34c00280077ab2ea803be5180003e274836b74001f34c05d1df1a1e95f4000287a92e0000a1e6b74000287afaa000038297280000e080001df1382bb74000287b5490007e3e
noncomputable def c4558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1901059900290) c4558tl c4558tr
noncomputable def c4558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1df101def89c0038000), (unpackWindows 13 3 5 0x525c95f576e9add00baa4ae5d535494aedbb5ad6b40028000), c4558t⟩
theorem c4558tl_closed : every (GhostNGram.checkLocal c4558M c4558S 2) c4558tl.values = true := by
  decide +kernel
theorem c4558tr_closed : every (GhostNGram.checkLocal c4558M c4558S 2) c4558tr.values = true := by
  decide +kernel
theorem c4558t_closed : every (GhostNGram.checkLocal c4558M c4558S 2) c4558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1901059900290) c4558tl c4558tr (by decide +kernel) c4558tl_closed c4558tr_closed
noncomputable def c4558 : VerifiedNonhalting4 := ⟨c4558M,
  GhostNGram.check_neverHalts c4558M c4558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4558t_closed)⟩
noncomputable def c4559M : Machine 4 := unpackMachine4 1110388477
noncomputable def c4559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff4fcc03c43f13030f0c00c0c303cc0ccc
noncomputable def c4559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcf0cecf38cf3cfcb00ecccb0f20fcb30e
noncomputable def c4559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4559tl c4559tr
noncomputable def c4559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4559t⟩
theorem c4559tl_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559tl.values = true := by
  decide +kernel
theorem c4559tr_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559tr.values = true := by
  decide +kernel
theorem c4559t_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4559tl c4559tr (by decide +kernel) c4559tl_closed c4559tr_closed
noncomputable def c4559 : VerifiedNonhalting4 := ⟨c4559M,
  GhostNGram.check_neverHalts c4559M c4559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4559t_closed)⟩
noncomputable def c4560M : Machine 4 := unpackMachine4 1113588477
noncomputable def c4560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f313330fcc30c4ff0ffc0cf000c3c30f3c0c0c
noncomputable def c4560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f3c3383cecf3b0320fc83fd0fc4cfd3ff700e
noncomputable def c4560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4560tl c4560tr
noncomputable def c4560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4560t⟩
theorem c4560tl_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560tl.values = true := by
  decide +kernel
theorem c4560tr_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560tr.values = true := by
  decide +kernel
theorem c4560t_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4560tl c4560tr (by decide +kernel) c4560tl_closed c4560tr_closed
noncomputable def c4560 : VerifiedNonhalting4 := ⟨c4560M,
  GhostNGram.check_neverHalts c4560M c4560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4560t_closed)⟩
noncomputable def c4561M : Machine 4 := unpackMachine4 1119988477
noncomputable def c4561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc83f103f43fd3330fcc00c0c0c3c300f1
noncomputable def c4561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fccc333ccccf3cc3b0ce0fcb3f2c03b3ce
noncomputable def c4561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4561tl c4561tr
noncomputable def c4561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4561t⟩
theorem c4561tl_closed : every (GhostNGram.checkLocal c4561M c4561S 1) c4561tl.values = true := by
  decide +kernel
theorem c4561tr_closed : every (GhostNGram.checkLocal c4561M c4561S 1) c4561tr.values = true := by
  decide +kernel
theorem c4561t_closed : every (GhostNGram.checkLocal c4561M c4561S 1) c4561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4561tl c4561tr (by decide +kernel) c4561tl_closed c4561tr_closed
noncomputable def c4561 : VerifiedNonhalting4 := ⟨c4561M,
  GhostNGram.check_neverHalts c4561M c4561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4561t_closed)⟩
noncomputable def c4562M : Machine 4 := unpackMachine4 1129588477
noncomputable def c4562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd03fc7303dcc3f43fcc000c0300c0cf3000f1
noncomputable def c4562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcccffe0c3ccc0fecfff4c03203fc8c3fe
noncomputable def c4562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c4562tl c4562tr
noncomputable def c4562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4562t⟩
theorem c4562tl_closed : every (GhostNGram.checkLocal c4562M c4562S 2) c4562tl.values = true := by
  decide +kernel
theorem c4562tr_closed : every (GhostNGram.checkLocal c4562M c4562S 2) c4562tr.values = true := by
  decide +kernel
theorem c4562t_closed : every (GhostNGram.checkLocal c4562M c4562S 2) c4562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c4562tl c4562tr (by decide +kernel) c4562tl_closed c4562tr_closed
noncomputable def c4562 : VerifiedNonhalting4 := ⟨c4562M,
  GhostNGram.check_neverHalts c4562M c4562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4562t_closed)⟩
noncomputable def c4563M : Machine 4 := unpackMachine4 1142388477
noncomputable def c4563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3fe33cf03ec0c83f2c3f83f13f300f1303003033c0ff033303fd
noncomputable def c4563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4563t⟩
theorem c4563t_closed : every (GhostNGram.checkLocal c4563M c4563S 1) c4563t.values = true := by
  decide +kernel
noncomputable def c4563 : VerifiedNonhalting4 := ⟨c4563M,
  GhostNGram.check_neverHalts c4563M c4563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4563t_closed)⟩
noncomputable def c4564M : Machine 4 := unpackMachine4 1145588477
noncomputable def c4564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc7ccc3f33c0c00c0c0c3333fcc
noncomputable def c4564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf30fcfffecff8ffe33cf03ec3fb0323ff7ffd0fc83fe
noncomputable def c4564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4564tl c4564tr
noncomputable def c4564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4564t⟩
theorem c4564tl_closed : every (GhostNGram.checkLocal c4564M c4564S 1) c4564tl.values = true := by
  decide +kernel
theorem c4564tr_closed : every (GhostNGram.checkLocal c4564M c4564S 1) c4564tr.values = true := by
  decide +kernel
theorem c4564t_closed : every (GhostNGram.checkLocal c4564M c4564S 1) c4564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4564tl c4564tr (by decide +kernel) c4564tl_closed c4564tr_closed
noncomputable def c4564 : VerifiedNonhalting4 := ⟨c4564M,
  GhostNGram.check_neverHalts c4564M c4564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4564t_closed)⟩
noncomputable def c4565M : Machine 4 := unpackMachine4 1151988477
noncomputable def c4565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f3c3f83f2c0fb3fe0ff40f10fc4ccc00c0c0c3f33032
noncomputable def c4565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4565t⟩
theorem c4565t_closed : every (GhostNGram.checkLocal c4565M c4565S 1) c4565t.values = true := by
  decide +kernel
noncomputable def c4565 : VerifiedNonhalting4 := ⟨c4565M,
  GhostNGram.check_neverHalts c4565M c4565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4565t_closed)⟩
noncomputable def c4566M : Machine 4 := unpackMachine4 1094396477
noncomputable def c4566tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2da0f6becd216a9dafb34adaa76becd2b681dafb342da076becd21681dafb342daa76becd21680007b34000af6bec90b680007b3485aa0001430000000018085a40000600002800050c000a76bec92b680007b34
noncomputable def c4566tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d5b00ed7d5016c03b5f56d0b00ed7d5b56cd7b6b0405b35edac1b42cd7b6b06d0b0003ac9000003b5e5400000032810000d7a4a0616abdafb34ada0f6becd0b6abdafb34adaaf6becd000035ed795
noncomputable def c4566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295724702516) c4566tll c4566tlr
noncomputable def c4566trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb6a80076ab0000f6bd20c00280076abb56cd7b60f805b35ed83eb42cd7b60f80001daf483b42c03b60fad0b000091e016c03b60f80550000382b42cd7b5f56d5b35ed7d5b5540000e0ad5b00ed83e
noncomputable def c4566trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b6abdaf6db2daaf6bdb6e16abdaf6db85a0f6bdb6c002bdaf6db2da0f6bdb6eb683daf6db85aa76bdb6eb681daf6db2daa76bdb6cb681daf6dbadaa001daac0029daf6db85a076bdb6eb6a9daf6db
noncomputable def c4566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2296331138731) c4566trl c4566trr
noncomputable def c4566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24484173781) c4566tl c4566tr
noncomputable def c4566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ed79daf6bda03b40038000), (unpackWindows 11 3 5 0x16adad0b00b6adab0b54b6ad6d085a05b400028000), c4566t⟩
theorem c4566tll_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566tll.values = true := by
  decide +kernel
theorem c4566tlr_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566tlr.values = true := by
  decide +kernel
theorem c4566tl_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295724702516) c4566tll c4566tlr (by decide +kernel) c4566tll_closed c4566tlr_closed
theorem c4566trl_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566trl.values = true := by
  decide +kernel
theorem c4566trr_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566trr.values = true := by
  decide +kernel
theorem c4566tr_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2296331138731) c4566trl c4566trr (by decide +kernel) c4566trl_closed c4566trr_closed
theorem c4566t_closed : every (GhostNGram.checkLocal c4566M c4566S 2) c4566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24484173781) c4566tl c4566tr (by decide +kernel) c4566tl_closed c4566tr_closed
noncomputable def c4566 : VerifiedNonhalting4 := ⟨c4566M,
  GhostNGram.check_neverHalts c4566M c4566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4566t_closed)⟩
noncomputable def c4567M : Machine 4 := unpackMachine4 1097596477
noncomputable def c4567tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef78017d64015e03f7590af78073d647bde01cf590af78017d64000a78cf490af7800dd64000000006035428000180000a0001431ef7800dd64
noncomputable def c4567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7bde06e5fa4baa0007ec5015e06e5fa4af781b97e97ea8000e65400000f19950000000ca0400046692817ea80001a35faa0000b9d
noncomputable def c4567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2175937806977) c4567tll c4567tlr
noncomputable def c4567trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17403c693805500003827bf400028d9efd0003a4e2bde0be5fa5ef782f97e92bde39e5fa5ef78e797e9015e0be5fa40029fb97e9
noncomputable def c4567trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17403f734defd0073cd32bf4005f34defd0017cd32bf4003734defd000dcd32bf4001e9d80001e33483000a001e2acafd0073cd3
noncomputable def c4567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2129498475102) c4567trl c4567trr
noncomputable def c4567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23503280105) c4567tl c4567tr
noncomputable def c4567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xfd002e78cc03980f1001a001c0018000), (unpackWindows 9 3 5 0x3dfa2bf402e9faa3def2bde02bc0028000), c4567t⟩
theorem c4567tll_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567tll.values = true := by
  decide +kernel
theorem c4567tlr_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567tlr.values = true := by
  decide +kernel
theorem c4567tl_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2175937806977) c4567tll c4567tlr (by decide +kernel) c4567tll_closed c4567tlr_closed
theorem c4567trl_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567trl.values = true := by
  decide +kernel
theorem c4567trr_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567trr.values = true := by
  decide +kernel
theorem c4567tr_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2129498475102) c4567trl c4567trr (by decide +kernel) c4567trl_closed c4567trr_closed
theorem c4567t_closed : every (GhostNGram.checkLocal c4567M c4567S 2) c4567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23503280105) c4567tl c4567tr (by decide +kernel) c4567tl_closed c4567tr_closed
noncomputable def c4567 : VerifiedNonhalting4 := ⟨c4567M,
  GhostNGram.check_neverHalts c4567M c4567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4567t_closed)⟩
noncomputable def c4568M : Machine 4 := unpackMachine4 1100796477
noncomputable def c4568tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xba900f9bf195da03e5ba752b80f96e96b5a03e5ba40003e29281000003be256ed680f96e9d4ae001f592ed68007d6495da001f5900029df1d2400000000600002800050c6b5a001f5900000003281
noncomputable def c4568tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x352e0007cd3bb74001f34e57d0007cd3000a001deac05d00ef946000077c520dadd0007cd3d4b8000287aedd0000a1e95f4000287a5ca00003826ea80000e0afaa00003826b740002878ba90007e3e
noncomputable def c4568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c4568tl c4568tr
noncomputable def c4568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3be203bc0038000), (unpackWindows 12 3 5 0xd4b92beaedd35ba0175a95cba94aedbb5ad6b40028000), c4568t⟩
theorem c4568tl_closed : every (GhostNGram.checkLocal c4568M c4568S 2) c4568tl.values = true := by
  decide +kernel
theorem c4568tr_closed : every (GhostNGram.checkLocal c4568M c4568S 2) c4568tr.values = true := by
  decide +kernel
theorem c4568t_closed : every (GhostNGram.checkLocal c4568M c4568S 2) c4568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c4568tl c4568tr (by decide +kernel) c4568tl_closed c4568tr_closed
noncomputable def c4568 : VerifiedNonhalting4 := ⟨c4568M,
  GhostNGram.check_neverHalts c4568M c4568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4568t_closed)⟩
noncomputable def c4569M : Machine 4 := unpackMachine4 1110396477
noncomputable def c4569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff4fcc03c43f13030f0c00c0c303cc0ccc
noncomputable def c4569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3ce33cc3f3c03b30ecccb0f2cfcb0ce
noncomputable def c4569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4569tl c4569tr
noncomputable def c4569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4569t⟩
theorem c4569tl_closed : every (GhostNGram.checkLocal c4569M c4569S 1) c4569tl.values = true := by
  decide +kernel
theorem c4569tr_closed : every (GhostNGram.checkLocal c4569M c4569S 1) c4569tr.values = true := by
  decide +kernel
theorem c4569t_closed : every (GhostNGram.checkLocal c4569M c4569S 1) c4569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4569tl c4569tr (by decide +kernel) c4569tl_closed c4569tr_closed
noncomputable def c4569 : VerifiedNonhalting4 := ⟨c4569M,
  GhostNGram.check_neverHalts c4569M c4569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4569t_closed)⟩
noncomputable def c4570M : Machine 4 := unpackMachine4 1119996477
noncomputable def c4570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc83f103f43fd3330fcc00c0c0c3c300f1
noncomputable def c4570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccf3333cc3f3c33b3cecfcb00ecc38c33
noncomputable def c4570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4570tl c4570tr
noncomputable def c4570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4570t⟩
theorem c4570tl_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570tl.values = true := by
  decide +kernel
theorem c4570tr_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570tr.values = true := by
  decide +kernel
theorem c4570t_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4570tl c4570tr (by decide +kernel) c4570tl_closed c4570tr_closed
noncomputable def c4570 : VerifiedNonhalting4 := ⟨c4570M,
  GhostNGram.check_neverHalts c4570M c4570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4570t_closed)⟩
noncomputable def c4571M : Machine 4 := unpackMachine4 1126396477
noncomputable def c4571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c3fd03fc73fcc003c4c0fdccf3330cc0cf30300c000c33030cc0303fcc
noncomputable def c4571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf33f3cc3cc33f303fccc3fe33ff8c03e33ff4c032303f830f3
noncomputable def c4571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4571tl c4571tr
noncomputable def c4571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c4571t⟩
theorem c4571tl_closed : every (GhostNGram.checkLocal c4571M c4571S 2) c4571tl.values = true := by
  decide +kernel
theorem c4571tr_closed : every (GhostNGram.checkLocal c4571M c4571S 2) c4571tr.values = true := by
  decide +kernel
theorem c4571t_closed : every (GhostNGram.checkLocal c4571M c4571S 2) c4571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4571tl c4571tr (by decide +kernel) c4571tl_closed c4571tr_closed
noncomputable def c4571 : VerifiedNonhalting4 := ⟨c4571M,
  GhostNGram.check_neverHalts c4571M c4571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4571t_closed)⟩
noncomputable def c4572M : Machine 4 := unpackMachine4 1142396477
noncomputable def c4572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3cff8cf3c0f83fdc0cb0fe03c4ccc3f30ff000c0cf030303f1
noncomputable def c4572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4572t⟩
theorem c4572t_closed : every (GhostNGram.checkLocal c4572M c4572S 1) c4572t.values = true := by
  decide +kernel
noncomputable def c4572 : VerifiedNonhalting4 := ⟨c4572M,
  GhostNGram.check_neverHalts c4572M c4572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4572t_closed)⟩
noncomputable def c4573M : Machine 4 := unpackMachine4 1151996477
noncomputable def c4573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff3cffb03ec3f8cf30ff40f10fc4ccc00c0c0c3f33032
noncomputable def c4573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4573t⟩
theorem c4573t_closed : every (GhostNGram.checkLocal c4573M c4573S 1) c4573t.values = true := by
  decide +kernel
noncomputable def c4573 : VerifiedNonhalting4 := ⟨c4573M,
  GhostNGram.check_neverHalts c4573M c4573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4573t_closed)⟩
noncomputable def c4574M : Machine 4 := unpackMachine4 1158244477
noncomputable def c4574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc00e0f380f100c0c0c0333032
noncomputable def c4574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4574t⟩
theorem c4574t_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574t.values = true := by
  decide +kernel
noncomputable def c4574 : VerifiedNonhalting4 := ⟨c4574M,
  GhostNGram.check_neverHalts c4574M c4574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4574t_closed)⟩
noncomputable def c4575M : Machine 4 := unpackMachine4 1161452477
noncomputable def c4575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403103c400d30300cc00c0c3000303cc
noncomputable def c4575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f380f333cc00e00cb0320fc80ce
noncomputable def c4575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4575tl c4575tr
noncomputable def c4575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4575t⟩
theorem c4575tl_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575tl.values = true := by
  decide +kernel
theorem c4575tr_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575tr.values = true := by
  decide +kernel
theorem c4575t_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4575tl c4575tr (by decide +kernel) c4575tl_closed c4575tr_closed
noncomputable def c4575 : VerifiedNonhalting4 := ⟨c4575M,
  GhostNGram.check_neverHalts c4575M c4575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4575t_closed)⟩
noncomputable def c4576M : Machine 4 := unpackMachine4 1161460477
noncomputable def c4576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0cdc0c83ce00c40f100c0c30303000d
noncomputable def c4576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4576t⟩
theorem c4576t_closed : every (GhostNGram.checkLocal c4576M c4576S 1) c4576t.values = true := by
  decide +kernel
noncomputable def c4576 : VerifiedNonhalting4 := ⟨c4576M,
  GhostNGram.check_neverHalts c4576M c4576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4576t_closed)⟩
noncomputable def c4577M : Machine 4 := unpackMachine4 1161468477
noncomputable def c4577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf03200383ce00c40f100c0c3030300cd
noncomputable def c4577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4577t⟩
theorem c4577t_closed : every (GhostNGram.checkLocal c4577M c4577S 1) c4577t.values = true := by
  decide +kernel
noncomputable def c4577 : VerifiedNonhalting4 := ⟨c4577M,
  GhostNGram.check_neverHalts c4577M c4577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4577t_closed)⟩
noncomputable def c4578M : Machine 4 := unpackMachine4 1161492477
noncomputable def c4578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3cfcb332c3c83ce0f340f10334c0c00c03303c33032
noncomputable def c4578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4578t⟩
theorem c4578t_closed : every (GhostNGram.checkLocal c4578M c4578S 1) c4578t.values = true := by
  decide +kernel
noncomputable def c4578 : VerifiedNonhalting4 := ⟨c4578M,
  GhostNGram.check_neverHalts c4578M c4578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4578t_closed)⟩
noncomputable def c4579M : Machine 4 := unpackMachine4 1161500477
noncomputable def c4579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce33cc0cd0f37032303033100c0cf03fc00f1
noncomputable def c4579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4579t⟩
theorem c4579t_closed : every (GhostNGram.checkLocal c4579M c4579S 1) c4579t.values = true := by
  decide +kernel
noncomputable def c4579 : VerifiedNonhalting4 := ⟨c4579M,
  GhostNGram.check_neverHalts c4579M c4579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4579t_closed)⟩
noncomputable def c4580M : Machine 4 := unpackMachine4 1161508477
noncomputable def c4580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83cdc0c80f100c0c0c3c300cd
noncomputable def c4580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3cec3c83f2cfc80f3
noncomputable def c4580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4580tl c4580tr
noncomputable def c4580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4580t⟩
theorem c4580tl_closed : every (GhostNGram.checkLocal c4580M c4580S 1) c4580tl.values = true := by
  decide +kernel
theorem c4580tr_closed : every (GhostNGram.checkLocal c4580M c4580S 1) c4580tr.values = true := by
  decide +kernel
theorem c4580t_closed : every (GhostNGram.checkLocal c4580M c4580S 1) c4580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4580tl c4580tr (by decide +kernel) c4580tl_closed c4580tr_closed
noncomputable def c4580 : VerifiedNonhalting4 := ⟨c4580M,
  GhostNGram.check_neverHalts c4580M c4580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4580t_closed)⟩
noncomputable def c4581M : Machine 4 := unpackMachine4 1161516477
noncomputable def c4581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc83cdc0c80f100c0c0c3c300cd
noncomputable def c4581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3cec3c83f2cfc8333
noncomputable def c4581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4581tl c4581tr
noncomputable def c4581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4581t⟩
theorem c4581tl_closed : every (GhostNGram.checkLocal c4581M c4581S 1) c4581tl.values = true := by
  decide +kernel
theorem c4581tr_closed : every (GhostNGram.checkLocal c4581M c4581S 1) c4581tr.values = true := by
  decide +kernel
theorem c4581t_closed : every (GhostNGram.checkLocal c4581M c4581S 1) c4581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4581tl c4581tr (by decide +kernel) c4581tl_closed c4581tr_closed
noncomputable def c4581 : VerifiedNonhalting4 := ⟨c4581M,
  GhostNGram.check_neverHalts c4581M c4581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4581t_closed)⟩
noncomputable def c4582M : Machine 4 := unpackMachine4 1161532477
noncomputable def c4582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3c0c83ce03c403030300fd
noncomputable def c4582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4582t⟩
theorem c4582t_closed : every (GhostNGram.checkLocal c4582M c4582S 1) c4582t.values = true := by
  decide +kernel
noncomputable def c4582 : VerifiedNonhalting4 := ⟨c4582M,
  GhostNGram.check_neverHalts c4582M c4582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4582t_closed)⟩
noncomputable def c4583M : Machine 4 := unpackMachine4 1161540477
noncomputable def c4583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4c3df0f7c3100c3c3030300f1
noncomputable def c4583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f3bfce33cc3ce33f7cfdc0cb3ce
noncomputable def c4583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4583tl c4583tr
noncomputable def c4583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4583t⟩
theorem c4583tl_closed : every (GhostNGram.checkLocal c4583M c4583S 1) c4583tl.values = true := by
  decide +kernel
theorem c4583tr_closed : every (GhostNGram.checkLocal c4583M c4583S 1) c4583tr.values = true := by
  decide +kernel
theorem c4583t_closed : every (GhostNGram.checkLocal c4583M c4583S 1) c4583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4583tl c4583tr (by decide +kernel) c4583tl_closed c4583tr_closed
noncomputable def c4583 : VerifiedNonhalting4 := ⟨c4583M,
  GhostNGram.check_neverHalts c4583M c4583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4583t_closed)⟩
noncomputable def c4584M : Machine 4 := unpackMachine4 1161548477
noncomputable def c4584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce33ccc0ec3f70320f380f1c3c4c0c00c0c30c0c40fd
noncomputable def c4584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4584t⟩
theorem c4584t_closed : every (GhostNGram.checkLocal c4584M c4584S 1) c4584t.values = true := by
  decide +kernel
noncomputable def c4584 : VerifiedNonhalting4 := ⟨c4584M,
  GhostNGram.check_neverHalts c4584M c4584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4584t_closed)⟩
noncomputable def c4585M : Machine 4 := unpackMachine4 1161572477
noncomputable def c4585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c4585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4fccf3303cccf33fcc
noncomputable def c4585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c4585tll c4585tlr
noncomputable def c4585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fd3fc7ff100f70fd
noncomputable def c4585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f3bfce33cc3cec0380cec33b3ce
noncomputable def c4585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4585trl c4585trr
noncomputable def c4585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4585tl c4585tr
noncomputable def c4585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4585t⟩
theorem c4585tll_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585tll.values = true := by
  decide +kernel
theorem c4585tlr_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585tlr.values = true := by
  decide +kernel
theorem c4585tl_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c4585tll c4585tlr (by decide +kernel) c4585tll_closed c4585tlr_closed
theorem c4585trl_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585trl.values = true := by
  decide +kernel
theorem c4585trr_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585trr.values = true := by
  decide +kernel
theorem c4585tr_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4585trl c4585trr (by decide +kernel) c4585trl_closed c4585trr_closed
theorem c4585t_closed : every (GhostNGram.checkLocal c4585M c4585S 1) c4585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4585tl c4585tr (by decide +kernel) c4585tl_closed c4585tr_closed
noncomputable def c4585 : VerifiedNonhalting4 := ⟨c4585M,
  GhostNGram.check_neverHalts c4585M c4585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4585t_closed)⟩
noncomputable def c4586M : Machine 4 := unpackMachine4 1161580477
noncomputable def c4586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f13333ccc00c0c303030031
noncomputable def c4586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfceff38cf3c0383ce03f70fdc0cb3ce
noncomputable def c4586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4586tl c4586tr
noncomputable def c4586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4586t⟩
theorem c4586tl_closed : every (GhostNGram.checkLocal c4586M c4586S 1) c4586tl.values = true := by
  decide +kernel
theorem c4586tr_closed : every (GhostNGram.checkLocal c4586M c4586S 1) c4586tr.values = true := by
  decide +kernel
theorem c4586t_closed : every (GhostNGram.checkLocal c4586M c4586S 1) c4586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4586tl c4586tr (by decide +kernel) c4586tl_closed c4586tr_closed
noncomputable def c4586 : VerifiedNonhalting4 := ⟨c4586M,
  GhostNGram.check_neverHalts c4586M c4586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4586t_closed)⟩
noncomputable def c4587M : Machine 4 := unpackMachine4 1161588477
noncomputable def c4587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3f20f38cf303f43fd00c0c0c03c7032
noncomputable def c4587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4587t⟩
theorem c4587t_closed : every (GhostNGram.checkLocal c4587M c4587S 1) c4587t.values = true := by
  decide +kernel
noncomputable def c4587 : VerifiedNonhalting4 := ⟨c4587M,
  GhostNGram.check_neverHalts c4587M c4587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4587t_closed)⟩
noncomputable def c4588M : Machine 4 := unpackMachine4 1161596477
noncomputable def c4588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3f20f38cf303f43fd00c0c0c03c7032
noncomputable def c4588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4588t⟩
theorem c4588t_closed : every (GhostNGram.checkLocal c4588M c4588S 1) c4588t.values = true := by
  decide +kernel
noncomputable def c4588 : VerifiedNonhalting4 := ⟨c4588M,
  GhostNGram.check_neverHalts c4588M c4588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4588t_closed)⟩
noncomputable def c4589M : Machine 4 := unpackMachine4 1164644477
noncomputable def c4589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f303383ce03cf0320fc80f100c0c0c00c800e
noncomputable def c4589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4589t⟩
theorem c4589t_closed : every (GhostNGram.checkLocal c4589M c4589S 1) c4589t.values = true := by
  decide +kernel
noncomputable def c4589 : VerifiedNonhalting4 := ⟨c4589M,
  GhostNGram.check_neverHalts c4589M c4589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4589t_closed)⟩
noncomputable def c4590M : Machine 4 := unpackMachine4 8847844477
noncomputable def c4590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33cf3f20f38ff3ccc80f1c0c8c0c00c03303c330f2
noncomputable def c4590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4590t⟩
theorem c4590t_closed : every (GhostNGram.checkLocal c4590M c4590S 1) c4590t.values = true := by
  decide +kernel
noncomputable def c4590 : VerifiedNonhalting4 := ⟨c4590M,
  GhostNGram.check_neverHalts c4590M c4590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4590t_closed)⟩
noncomputable def c4591M : Machine 4 := unpackMachine4 15247844477
noncomputable def c4591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f38cf303c40303033032
noncomputable def c4591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4591t⟩
theorem c4591t_closed : every (GhostNGram.checkLocal c4591M c4591S 1) c4591t.values = true := by
  decide +kernel
noncomputable def c4591 : VerifiedNonhalting4 := ⟨c4591M,
  GhostNGram.check_neverHalts c4591M c4591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4591t_closed)⟩
noncomputable def c4592M : Machine 4 := unpackMachine4 22927844477
noncomputable def c4592tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f233fc4c03230fc4c0f100fc40ff1ccf3330cc0cf33300c000c0300c0c33000f1
noncomputable def c4592tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303ffc03fc03ffc00fc33f3ccfcc00ff0c3cccfcec00ccc3ce3033803ce03f3b30f3
noncomputable def c4592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c4592tl c4592tr
noncomputable def c4592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c4592t⟩
theorem c4592tl_closed : every (GhostNGram.checkLocal c4592M c4592S 2) c4592tl.values = true := by
  decide +kernel
theorem c4592tr_closed : every (GhostNGram.checkLocal c4592M c4592S 2) c4592tr.values = true := by
  decide +kernel
theorem c4592t_closed : every (GhostNGram.checkLocal c4592M c4592S 2) c4592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c4592tl c4592tr (by decide +kernel) c4592tl_closed c4592tr_closed
noncomputable def c4592 : VerifiedNonhalting4 := ⟨c4592M,
  GhostNGram.check_neverHalts c4592M c4592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4592t_closed)⟩
noncomputable def c4593M : Machine 4 := unpackMachine4 1174244477
noncomputable def c4593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3c3cb3f20f380f1c0c8c0c00c03303c33332
noncomputable def c4593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4593t⟩
theorem c4593t_closed : every (GhostNGram.checkLocal c4593M c4593S 1) c4593t.values = true := by
  decide +kernel
noncomputable def c4593 : VerifiedNonhalting4 := ⟨c4593M,
  GhostNGram.check_neverHalts c4593M c4593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4593t_closed)⟩
noncomputable def c4594M : Machine 4 := unpackMachine4 1177452477
noncomputable def c4594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c40cc0f300313fc000c00c0c3033c0c0c
noncomputable def c4594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3ce03cccf30fc800e0f34032c0c80ce
noncomputable def c4594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4594tl c4594tr
noncomputable def c4594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4594t⟩
theorem c4594tl_closed : every (GhostNGram.checkLocal c4594M c4594S 1) c4594tl.values = true := by
  decide +kernel
theorem c4594tr_closed : every (GhostNGram.checkLocal c4594M c4594S 1) c4594tr.values = true := by
  decide +kernel
theorem c4594t_closed : every (GhostNGram.checkLocal c4594M c4594S 1) c4594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4594tl c4594tr (by decide +kernel) c4594tl_closed c4594tr_closed
noncomputable def c4594 : VerifiedNonhalting4 := ⟨c4594M,
  GhostNGram.check_neverHalts c4594M c4594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4594t_closed)⟩
noncomputable def c4595M : Machine 4 := unpackMachine4 1177460477
noncomputable def c4595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38cf30f3400d03370320cc4c0c00c4cf000c0c303fc00f1
noncomputable def c4595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4595t⟩
theorem c4595t_closed : every (GhostNGram.checkLocal c4595M c4595S 1) c4595t.values = true := by
  decide +kernel
noncomputable def c4595 : VerifiedNonhalting4 := ⟨c4595M,
  GhostNGram.check_neverHalts c4595M c4595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4595t_closed)⟩
noncomputable def c4596M : Machine 4 := unpackMachine4 1177468477
noncomputable def c4596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce33cc3cdc0c80ce303033100c0cf03fc00f1
noncomputable def c4596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4596t⟩
theorem c4596t_closed : every (GhostNGram.checkLocal c4596M c4596S 1) c4596t.values = true := by
  decide +kernel
noncomputable def c4596 : VerifiedNonhalting4 := ⟨c4596M,
  GhostNGram.check_neverHalts c4596M c4596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4596t_closed)⟩
noncomputable def c4597M : Machine 4 := unpackMachine4 1177492477
noncomputable def c4597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3ce33cf0f2c0cb332cfc80f13c303313fc00300cc0cf030303cd
noncomputable def c4597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4597t⟩
theorem c4597t_closed : every (GhostNGram.checkLocal c4597M c4597S 1) c4597t.values = true := by
  decide +kernel
noncomputable def c4597 : VerifiedNonhalting4 := ⟨c4597M,
  GhostNGram.check_neverHalts c4597M c4597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4597t_closed)⟩
noncomputable def c4598M : Machine 4 := unpackMachine4 1177500477
noncomputable def c4598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3cdc0c83ce303033100c0cf03fc00f1
noncomputable def c4598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4598t⟩
theorem c4598t_closed : every (GhostNGram.checkLocal c4598M c4598S 1) c4598t.values = true := by
  decide +kernel
noncomputable def c4598 : VerifiedNonhalting4 := ⟨c4598M,
  GhostNGram.check_neverHalts c4598M c4598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4598t_closed)⟩
noncomputable def c4599M : Machine 4 := unpackMachine4 1177508477
noncomputable def c4599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c4599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fcf3f2cccb0f20fc83ce
noncomputable def c4599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4599tl c4599tr
noncomputable def c4599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4599t⟩
theorem c4599tl_closed : every (GhostNGram.checkLocal c4599M c4599S 1) c4599tl.values = true := by
  decide +kernel
theorem c4599tr_closed : every (GhostNGram.checkLocal c4599M c4599S 1) c4599tr.values = true := by
  decide +kernel
theorem c4599t_closed : every (GhostNGram.checkLocal c4599M c4599S 1) c4599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4599tl c4599tr (by decide +kernel) c4599tl_closed c4599tr_closed
noncomputable def c4599 : VerifiedNonhalting4 := ⟨c4599M,
  GhostNGram.check_neverHalts c4599M c4599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4599t_closed)⟩
noncomputable def c4600M : Machine 4 := unpackMachine4 1177516477
noncomputable def c4600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c4600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ccccf30fcf3f203cb0f20fc83ce
noncomputable def c4600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4600tl c4600tr
noncomputable def c4600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4600t⟩
theorem c4600tl_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600tl.values = true := by
  decide +kernel
theorem c4600tr_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600tr.values = true := by
  decide +kernel
theorem c4600t_closed : every (GhostNGram.checkLocal c4600M c4600S 1) c4600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4600tl c4600tr (by decide +kernel) c4600tl_closed c4600tr_closed
noncomputable def c4600 : VerifiedNonhalting4 := ⟨c4600M,
  GhostNGram.check_neverHalts c4600M c4600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4600t_closed)⟩
noncomputable def c4601M : Machine 4 := unpackMachine4 1177532477
noncomputable def c4601tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf033ff03033cf000c3c3033c0ff0
noncomputable def c4601tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc43313cc4c31f330fccff33c31
noncomputable def c4601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c4601tll c4601tlr
noncomputable def c4601trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd0cf4f3dfcf7cfd
noncomputable def c4601trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffce33cf3cec03b0ce0f38fce
noncomputable def c4601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4601trl c4601trr
noncomputable def c4601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4601tl c4601tr
noncomputable def c4601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4601t⟩
theorem c4601tll_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tll.values = true := by
  decide +kernel
theorem c4601tlr_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tlr.values = true := by
  decide +kernel
theorem c4601tl_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c4601tll c4601tlr (by decide +kernel) c4601tll_closed c4601tlr_closed
theorem c4601trl_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601trl.values = true := by
  decide +kernel
theorem c4601trr_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601trr.values = true := by
  decide +kernel
theorem c4601tr_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4601trl c4601trr (by decide +kernel) c4601trl_closed c4601trr_closed
theorem c4601t_closed : every (GhostNGram.checkLocal c4601M c4601S 1) c4601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4601tl c4601tr (by decide +kernel) c4601tl_closed c4601tr_closed
noncomputable def c4601 : VerifiedNonhalting4 := ⟨c4601M,
  GhostNGram.check_neverHalts c4601M c4601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4601t_closed)⟩
noncomputable def c4602M : Machine 4 := unpackMachine4 1177540477
noncomputable def c4602tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccffc0c0cf033cf000c3c3033c0ff0
noncomputable def c4602tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c4f3130c7c310cc7f31
noncomputable def c4602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c4602tll c4602tlr
noncomputable def c4602trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff7f3df0f433d3cf4cfd
noncomputable def c4602trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffce33cf3cec03b0ce0f38fce
noncomputable def c4602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4602trl c4602trr
noncomputable def c4602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4602tl c4602tr
noncomputable def c4602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4602t⟩
theorem c4602tll_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602tll.values = true := by
  decide +kernel
theorem c4602tlr_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602tlr.values = true := by
  decide +kernel
theorem c4602tl_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c4602tll c4602tlr (by decide +kernel) c4602tll_closed c4602tlr_closed
theorem c4602trl_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602trl.values = true := by
  decide +kernel
theorem c4602trr_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602trr.values = true := by
  decide +kernel
theorem c4602tr_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4602trl c4602trr (by decide +kernel) c4602trl_closed c4602trr_closed
theorem c4602t_closed : every (GhostNGram.checkLocal c4602M c4602S 1) c4602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4602tl c4602tr (by decide +kernel) c4602tl_closed c4602tr_closed
noncomputable def c4602 : VerifiedNonhalting4 := ⟨c4602M,
  GhostNGram.check_neverHalts c4602M c4602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4602t_closed)⟩
noncomputable def c4603M : Machine 4 := unpackMachine4 1177572477
noncomputable def c4603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc43cc3030ccc3f303f03fc0cf000c3c30f3c3ff0
noncomputable def c4603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38cf3033b0ce0f38ffdc0c8cfd03c43f10ff700e
noncomputable def c4603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c4603tl c4603tr
noncomputable def c4603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4603t⟩
theorem c4603tl_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603tl.values = true := by
  decide +kernel
theorem c4603tr_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603tr.values = true := by
  decide +kernel
theorem c4603t_closed : every (GhostNGram.checkLocal c4603M c4603S 1) c4603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c4603tl c4603tr (by decide +kernel) c4603tl_closed c4603tr_closed
noncomputable def c4603 : VerifiedNonhalting4 := ⟨c4603M,
  GhostNGram.check_neverHalts c4603M c4603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4603t_closed)⟩
noncomputable def c4604M : Machine 4 := unpackMachine4 1177580477
noncomputable def c4604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc4c0c3330fccf3c0ff000c3c3033c3ff0
noncomputable def c4604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce33cf00ec3383ce0ff4ffd03c43f133f7032
noncomputable def c4604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c4604tl c4604tr
noncomputable def c4604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4604t⟩
theorem c4604tl_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604tl.values = true := by
  decide +kernel
theorem c4604tr_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604tr.values = true := by
  decide +kernel
theorem c4604t_closed : every (GhostNGram.checkLocal c4604M c4604S 1) c4604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c4604tl c4604tr (by decide +kernel) c4604tl_closed c4604tr_closed
noncomputable def c4604 : VerifiedNonhalting4 := ⟨c4604M,
  GhostNGram.check_neverHalts c4604M c4604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4604t_closed)⟩
noncomputable def c4605M : Machine 4 := unpackMachine4 1177588477
noncomputable def c4605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f3c0c83f20f3833103c4ff000c0cf030303fd
noncomputable def c4605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4605t⟩
theorem c4605t_closed : every (GhostNGram.checkLocal c4605M c4605S 1) c4605t.values = true := by
  decide +kernel
noncomputable def c4605 : VerifiedNonhalting4 := ⟨c4605M,
  GhostNGram.check_neverHalts c4605M c4605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4605t_closed)⟩
noncomputable def c4606M : Machine 4 := unpackMachine4 1177596477
noncomputable def c4606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f3c0c83f20f3833103c4ff000c0cf030303fd
noncomputable def c4606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4606t⟩
theorem c4606t_closed : every (GhostNGram.checkLocal c4606M c4606S 1) c4606t.values = true := by
  decide +kernel
noncomputable def c4606 : VerifiedNonhalting4 := ⟨c4606M,
  GhostNGram.check_neverHalts c4606M c4606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4606t_closed)⟩
noncomputable def c4607M : Machine 4 := unpackMachine4 1180644477
noncomputable def c4607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f30f383f2cfc80f3cccb0320cc8f0c00c0c0c03c70f2
noncomputable def c4607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4607t⟩
theorem c4607t_closed : every (GhostNGram.checkLocal c4607M c4607S 1) c4607t.values = true := by
  decide +kernel
noncomputable def c4607 : VerifiedNonhalting4 := ⟨c4607M,
  GhostNGram.check_neverHalts c4607M c4607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4607t_closed)⟩
noncomputable def c4608M : Machine 4 := unpackMachine4 1183844477
noncomputable def c4608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f30f383f2cfc833303cb032ccc8f0c00c0c0c03c70f2
noncomputable def c4608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4608t⟩
theorem c4608t_closed : every (GhostNGram.checkLocal c4608M c4608S 1) c4608t.values = true := by
  decide +kernel
noncomputable def c4608 : VerifiedNonhalting4 := ⟨c4608M,
  GhostNGram.check_neverHalts c4608M c4608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4608t_closed)⟩
noncomputable def c4609M : Machine 4 := unpackMachine4 1190252477
noncomputable def c4609tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d240000382b46c000e51405400003820000000ca0400a9d6fb2cadaa75becb00db0003945001a001ecb1b69000040c8da40001032368800018000000000601b688000180000a0001032b688007b2c
noncomputable def c4609tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a75bd76eb689d6f5db6da4001d68ed1b00eb7ca000a001d68e36900075a3b56cb7aeb1ad5b00eb8be056cb7aeb180002debab6036c000227ad1b000089e056c03ae2f80db00eb7ca
noncomputable def c4609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 964246) c4609tl c4609tr
noncomputable def c4609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ade03ac0038000), (unpackWindows 12 3 5 0xb56c0adad1b01b6adaa005636936d2ada200340028000), c4609t⟩
theorem c4609tl_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609tl.values = true := by
  decide +kernel
theorem c4609tr_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609tr.values = true := by
  decide +kernel
theorem c4609t_closed : every (GhostNGram.checkLocal c4609M c4609S 2) c4609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 964246) c4609tl c4609tr (by decide +kernel) c4609tl_closed c4609tr_closed
noncomputable def c4609 : VerifiedNonhalting4 := ⟨c4609M,
  GhostNGram.check_neverHalts c4609M c4609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4609t_closed)⟩
noncomputable def c4610M : Machine 4 := unpackMachine4 1190260477
noncomputable def c4610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ffb3fec0c80cdc33703ec3c403103c4c0c00c0c30333000d
noncomputable def c4610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4610t⟩
theorem c4610t_closed : every (GhostNGram.checkLocal c4610M c4610S 1) c4610t.values = true := by
  decide +kernel
noncomputable def c4610 : VerifiedNonhalting4 := ⟨c4610M,
  GhostNGram.check_neverHalts c4610M c4610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4610t_closed)⟩
noncomputable def c4611M : Machine 4 := unpackMachine4 1190268477
noncomputable def c4611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8cf3c0fb03200f83fe03340f1c3c4c0c00c0c3033330cd
noncomputable def c4611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4611t⟩
theorem c4611t_closed : every (GhostNGram.checkLocal c4611M c4611S 1) c4611t.values = true := by
  decide +kernel
noncomputable def c4611 : VerifiedNonhalting4 := ⟨c4611M,
  GhostNGram.check_neverHalts c4611M c4611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4611t_closed)⟩
noncomputable def c4612M : Machine 4 := unpackMachine4 1190292477
noncomputable def c4612tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ccc03333f0cc3c33cf0cffc333300fcc00330000c330300ccc33f30
noncomputable def c4612tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff3000f10cf3333cc0ff3330cc0f3333f0cccc303f0c0c3333ccc
noncomputable def c4612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c4612tll c4612tlr
noncomputable def c4612trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f8c33e333c8c3f233fc8cfcd300c8cccd303340ccd30f34c0f2
noncomputable def c4612trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff3cc3cc33f3ccfcc0ffe33ff803fe303f8ccfe30ff830f3
noncomputable def c4612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c4612trl c4612trr
noncomputable def c4612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c4612tl c4612tr
noncomputable def c4612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c4612t⟩
theorem c4612tll_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612tll.values = true := by
  decide +kernel
theorem c4612tlr_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612tlr.values = true := by
  decide +kernel
theorem c4612tl_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c4612tll c4612tlr (by decide +kernel) c4612tll_closed c4612tlr_closed
theorem c4612trl_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612trl.values = true := by
  decide +kernel
theorem c4612trr_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612trr.values = true := by
  decide +kernel
theorem c4612tr_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c4612trl c4612trr (by decide +kernel) c4612trl_closed c4612trr_closed
theorem c4612t_closed : every (GhostNGram.checkLocal c4612M c4612S 2) c4612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c4612tl c4612tr (by decide +kernel) c4612tl_closed c4612tr_closed
noncomputable def c4612 : VerifiedNonhalting4 := ⟨c4612M,
  GhostNGram.check_neverHalts c4612M c4612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4612t_closed)⟩
noncomputable def c4613M : Machine 4 := unpackMachine4 1190300477
noncomputable def c4613tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c4613tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cc73313cc70313330fcc00c4c31
noncomputable def c4613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c4613tll c4613tlr
noncomputable def c4613trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320f373cd3f370cd0c3730d0334ccd
noncomputable def c4613trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ffb3fe33cf33ec3cb3f2c0fb0fe
noncomputable def c4613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4613trl c4613trr
noncomputable def c4613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c4613tl c4613tr
noncomputable def c4613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c4613t⟩
theorem c4613tll_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613tll.values = true := by
  decide +kernel
theorem c4613tlr_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613tlr.values = true := by
  decide +kernel
theorem c4613tl_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c4613tll c4613tlr (by decide +kernel) c4613tll_closed c4613tlr_closed
theorem c4613trl_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613trl.values = true := by
  decide +kernel
theorem c4613trr_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613trr.values = true := by
  decide +kernel
theorem c4613tr_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4613trl c4613trr (by decide +kernel) c4613trl_closed c4613trr_closed
theorem c4613t_closed : every (GhostNGram.checkLocal c4613M c4613S 1) c4613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c4613tl c4613tr (by decide +kernel) c4613tl_closed c4613tr_closed
noncomputable def c4613 : VerifiedNonhalting4 := ⟨c4613M,
  GhostNGram.check_neverHalts c4613M c4613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4613t_closed)⟩
noncomputable def c4614M : Machine 4 := unpackMachine4 1190316477
noncomputable def c4614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c8c0f2003c433ccccf30c0cd0c330330cccc30300c000c33030cc03330cc
noncomputable def c4614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f3ccfcc30f30cccf3333cc3ccc3fe03ff8ccfe303f80cfe00ff8cffe
noncomputable def c4614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c4614tl c4614tr
noncomputable def c4614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c4614t⟩
theorem c4614tl_closed : every (GhostNGram.checkLocal c4614M c4614S 2) c4614tl.values = true := by
  decide +kernel
theorem c4614tr_closed : every (GhostNGram.checkLocal c4614M c4614S 2) c4614tr.values = true := by
  decide +kernel
theorem c4614t_closed : every (GhostNGram.checkLocal c4614M c4614S 2) c4614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c4614tl c4614tr (by decide +kernel) c4614tl_closed c4614tr_closed
noncomputable def c4614 : VerifiedNonhalting4 := ⟨c4614M,
  GhostNGram.check_neverHalts c4614M c4614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4614t_closed)⟩
noncomputable def c4615M : Machine 4 := unpackMachine4 1190332477
noncomputable def c4615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe33cf03ec3f70320ff80f1c3c4c0c00c0c3033300fd
noncomputable def c4615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4615t⟩
theorem c4615t_closed : every (GhostNGram.checkLocal c4615M c4615S 1) c4615t.values = true := by
  decide +kernel
noncomputable def c4615 : VerifiedNonhalting4 := ⟨c4615M,
  GhostNGram.check_neverHalts c4615M c4615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4615t_closed)⟩
noncomputable def c4616M : Machine 4 := unpackMachine4 1190340477
noncomputable def c4616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3103c70f13030ccc00c0c30f0c3ccc
noncomputable def c4616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf3fe3ffbffec0cb03ec3f4cfdf3f43fe
noncomputable def c4616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4616tl c4616tr
noncomputable def c4616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4616t⟩
theorem c4616tl_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616tl.values = true := by
  decide +kernel
theorem c4616tr_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616tr.values = true := by
  decide +kernel
theorem c4616t_closed : every (GhostNGram.checkLocal c4616M c4616S 1) c4616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4616tl c4616tr (by decide +kernel) c4616tl_closed c4616tr_closed
noncomputable def c4616 : VerifiedNonhalting4 := ⟨c4616M,
  GhostNGram.check_neverHalts c4616M c4616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4616t_closed)⟩
noncomputable def c4617M : Machine 4 := unpackMachine4 1190348477
noncomputable def c4617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f40f1c3c40fd3030ccc00c0c30f0c3ccc
noncomputable def c4617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccffefff8cf3f0f83fec0cb03e30fb3fe
noncomputable def c4617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4617tl c4617tr
noncomputable def c4617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4617t⟩
theorem c4617tl_closed : every (GhostNGram.checkLocal c4617M c4617S 1) c4617tl.values = true := by
  decide +kernel
theorem c4617tr_closed : every (GhostNGram.checkLocal c4617M c4617S 1) c4617tr.values = true := by
  decide +kernel
theorem c4617t_closed : every (GhostNGram.checkLocal c4617M c4617S 1) c4617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4617tl c4617tr (by decide +kernel) c4617tl_closed c4617tr_closed
noncomputable def c4617 : VerifiedNonhalting4 := ⟨c4617M,
  GhostNGram.check_neverHalts c4617M c4617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4617t_closed)⟩
noncomputable def c4618M : Machine 4 := unpackMachine4 1190372477
noncomputable def c4618tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333ff030333f000c0c300fc0ff0
noncomputable def c4618tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7fcc0f333cc3f300f1
noncomputable def c4618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c4618tll c4618tlr
noncomputable def c4618trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff43fdffc40fdc3f73fd
noncomputable def c4618trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfffe33cf3fe03fb0fe0ff8ffe
noncomputable def c4618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4618trl c4618trr
noncomputable def c4618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4618tl c4618tr
noncomputable def c4618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4618t⟩
theorem c4618tll_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618tll.values = true := by
  decide +kernel
theorem c4618tlr_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618tlr.values = true := by
  decide +kernel
theorem c4618tl_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c4618tll c4618tlr (by decide +kernel) c4618tll_closed c4618tlr_closed
theorem c4618trl_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618trl.values = true := by
  decide +kernel
theorem c4618trr_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618trr.values = true := by
  decide +kernel
theorem c4618tr_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4618trl c4618trr (by decide +kernel) c4618trl_closed c4618trr_closed
theorem c4618t_closed : every (GhostNGram.checkLocal c4618M c4618S 1) c4618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4618tl c4618tr (by decide +kernel) c4618tl_closed c4618tr_closed
noncomputable def c4618 : VerifiedNonhalting4 := ⟨c4618M,
  GhostNGram.check_neverHalts c4618M c4618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4618t_closed)⟩
noncomputable def c4619M : Machine 4 := unpackMachine4 1190380477
noncomputable def c4619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13333ccc00c0c3030300f1
noncomputable def c4619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccffefff8cf3c0f83fe03f70fdc0cb3fe
noncomputable def c4619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4619tl c4619tr
noncomputable def c4619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4619t⟩
theorem c4619tl_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619tl.values = true := by
  decide +kernel
theorem c4619tr_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619tr.values = true := by
  decide +kernel
theorem c4619t_closed : every (GhostNGram.checkLocal c4619M c4619S 1) c4619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4619tl c4619tr (by decide +kernel) c4619tl_closed c4619tr_closed
noncomputable def c4619 : VerifiedNonhalting4 := ⟨c4619M,
  GhostNGram.check_neverHalts c4619M c4619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4619t_closed)⟩
noncomputable def c4620M : Machine 4 := unpackMachine4 1190396477
noncomputable def c4620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f433ccccf3000f1cc03030cc000c330300c03330cc
noncomputable def c4620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcc30f3cc3cc33f330ff80ffe300f8c0fe00ff8cffe
noncomputable def c4620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c4620tl c4620tr
noncomputable def c4620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c4620t⟩
theorem c4620tl_closed : every (GhostNGram.checkLocal c4620M c4620S 2) c4620tl.values = true := by
  decide +kernel
theorem c4620tr_closed : every (GhostNGram.checkLocal c4620M c4620S 2) c4620tr.values = true := by
  decide +kernel
theorem c4620t_closed : every (GhostNGram.checkLocal c4620M c4620S 2) c4620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c4620tl c4620tr (by decide +kernel) c4620tl_closed c4620tr_closed
noncomputable def c4620 : VerifiedNonhalting4 := ⟨c4620M,
  GhostNGram.check_neverHalts c4620M c4620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4620t_closed)⟩
noncomputable def c4621M : Machine 4 := unpackMachine4 1193460477
noncomputable def c4621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ffb3fe33340cdc33703200340f1c3c4c0c00c0c3000c700d
noncomputable def c4621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4621t⟩
theorem c4621t_closed : every (GhostNGram.checkLocal c4621M c4621S 1) c4621t.values = true := by
  decide +kernel
noncomputable def c4621 : VerifiedNonhalting4 := ⟨c4621M,
  GhostNGram.check_neverHalts c4621M c4621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4621t_closed)⟩
noncomputable def c4622M : Machine 4 := unpackMachine4 1193468477
noncomputable def c4622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8cf3c0cb03e0ff80f1c3c4c0c00c3c3030c4ccd
noncomputable def c4622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4622t⟩
theorem c4622t_closed : every (GhostNGram.checkLocal c4622M c4622S 1) c4622t.values = true := by
  decide +kernel
noncomputable def c4622 : VerifiedNonhalting4 := ⟨c4622M,
  GhostNGram.check_neverHalts c4622M c4622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4622t_closed)⟩
noncomputable def c4623M : Machine 4 := unpackMachine4 1193492477
noncomputable def c4623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f303c83f20ff8ccd3f3430c00c0c0c03c7032
noncomputable def c4623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4623t⟩
theorem c4623t_closed : every (GhostNGram.checkLocal c4623M c4623S 1) c4623t.values = true := by
  decide +kernel
noncomputable def c4623 : VerifiedNonhalting4 := ⟨c4623M,
  GhostNGram.check_neverHalts c4623M c4623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4623t_closed)⟩
noncomputable def c4624M : Machine 4 := unpackMachine4 1193500477
noncomputable def c4624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10c34f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c4624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3f20ff8cf3c0cb33233343cd3f370f2
noncomputable def c4624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4624tl c4624tr
noncomputable def c4624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4624t⟩
theorem c4624tl_closed : every (GhostNGram.checkLocal c4624M c4624S 1) c4624tl.values = true := by
  decide +kernel
theorem c4624tr_closed : every (GhostNGram.checkLocal c4624M c4624S 1) c4624tr.values = true := by
  decide +kernel
theorem c4624t_closed : every (GhostNGram.checkLocal c4624M c4624S 1) c4624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4624tl c4624tr (by decide +kernel) c4624tl_closed c4624tr_closed
noncomputable def c4624 : VerifiedNonhalting4 := ⟨c4624M,
  GhostNGram.check_neverHalts c4624M c4624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4624t_closed)⟩
noncomputable def c4625M : Machine 4 := unpackMachine4 1193508477
noncomputable def c4625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c0c0cf030cf1
noncomputable def c4625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfffe33cc3fe0cf8f3efcf8ffe
noncomputable def c4625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4625tl c4625tr
noncomputable def c4625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4625t⟩
theorem c4625tl_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625tl.values = true := by
  decide +kernel
theorem c4625tr_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625tr.values = true := by
  decide +kernel
theorem c4625t_closed : every (GhostNGram.checkLocal c4625M c4625S 1) c4625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4625tl c4625tr (by decide +kernel) c4625tl_closed c4625tr_closed
noncomputable def c4625 : VerifiedNonhalting4 := ⟨c4625M,
  GhostNGram.check_neverHalts c4625M c4625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4625t_closed)⟩
noncomputable def c4626M : Machine 4 := unpackMachine4 1193532477
noncomputable def c4626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30ff8ffefff8cfdf3f7c0c00c0c0c03c7032
noncomputable def c4626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4626t⟩
theorem c4626t_closed : every (GhostNGram.checkLocal c4626M c4626S 1) c4626t.values = true := by
  decide +kernel
noncomputable def c4626 : VerifiedNonhalting4 := ⟨c4626M,
  GhostNGram.check_neverHalts c4626M c4626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4626t_closed)⟩
noncomputable def c4627M : Machine 4 := unpackMachine4 1193540477
noncomputable def c4627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ffb0320ffbffe33f40f1f0f4c0c00c3c30f0c7cfd
noncomputable def c4627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4627t⟩
theorem c4627t_closed : every (GhostNGram.checkLocal c4627M c4627S 1) c4627t.values = true := by
  decide +kernel
noncomputable def c4627 : VerifiedNonhalting4 := ⟨c4627M,
  GhostNGram.check_neverHalts c4627M c4627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4627t_closed)⟩
noncomputable def c4628M : Machine 4 := unpackMachine4 1193548477
noncomputable def c4628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ffbc3e0ffbffef3f40f133f4c0c00c3c30f0c7032
noncomputable def c4628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4628t⟩
theorem c4628t_closed : every (GhostNGram.checkLocal c4628M c4628S 1) c4628t.values = true := by
  decide +kernel
noncomputable def c4628 : VerifiedNonhalting4 := ⟨c4628M,
  GhostNGram.check_neverHalts c4628M c4628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4628t_closed)⟩
noncomputable def c4629M : Machine 4 := unpackMachine4 1193572477
noncomputable def c4629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8cf300f8cfdc0c80fe03c43cc30c4c0c00c3c300330c3d
noncomputable def c4629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4629t⟩
theorem c4629t_closed : every (GhostNGram.checkLocal c4629M c4629S 1) c4629t.values = true := by
  decide +kernel
noncomputable def c4629 : VerifiedNonhalting4 := ⟨c4629M,
  GhostNGram.check_neverHalts c4629M c4629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4629t_closed)⟩
noncomputable def c4630M : Machine 4 := unpackMachine4 1193580477
noncomputable def c4630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f7ff130f73f1c3c43f13fc4c313f33fcc3330030f0c0c0cf3300f1
noncomputable def c4630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fff8cf3cffb0fe0ff8ffec0c8ffdfff43fd33f7cfdcff703e
noncomputable def c4630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4630tl c4630tr
noncomputable def c4630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4630t⟩
theorem c4630tl_closed : every (GhostNGram.checkLocal c4630M c4630S 1) c4630tl.values = true := by
  decide +kernel
theorem c4630tr_closed : every (GhostNGram.checkLocal c4630M c4630S 1) c4630tr.values = true := by
  decide +kernel
theorem c4630t_closed : every (GhostNGram.checkLocal c4630M c4630S 1) c4630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4630tl c4630tr (by decide +kernel) c4630tl_closed c4630tr_closed
noncomputable def c4630 : VerifiedNonhalting4 := ⟨c4630M,
  GhostNGram.check_neverHalts c4630M c4630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4630t_closed)⟩
noncomputable def c4631M : Machine 4 := unpackMachine4 1193588477
noncomputable def c4631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3c0c83fe03c40303030cfd
noncomputable def c4631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4631t⟩
theorem c4631t_closed : every (GhostNGram.checkLocal c4631M c4631S 1) c4631t.values = true := by
  decide +kernel
noncomputable def c4631 : VerifiedNonhalting4 := ⟨c4631M,
  GhostNGram.check_neverHalts c4631M c4631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4631t_closed)⟩
noncomputable def c4632M : Machine 4 := unpackMachine4 8876644477
noncomputable def c4632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f0c80f2c3cbf0c03c430c00c0c0c3c33032
noncomputable def c4632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0fccff3ffcfffe33cc3fe33fbcfe3ffbcf3
noncomputable def c4632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4632tl c4632tr
noncomputable def c4632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4632t⟩
theorem c4632tl_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632tl.values = true := by
  decide +kernel
theorem c4632tr_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632tr.values = true := by
  decide +kernel
theorem c4632t_closed : every (GhostNGram.checkLocal c4632M c4632S 1) c4632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4632tl c4632tr (by decide +kernel) c4632tl_closed c4632tr_closed
noncomputable def c4632 : VerifiedNonhalting4 := ⟨c4632M,
  GhostNGram.check_neverHalts c4632M c4632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4632t_closed)⟩
noncomputable def c4633M : Machine 4 := unpackMachine4 21676644477
noncomputable def c4633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3ec3c7032f0c8fccff303cc00c0c0ccf300f1
noncomputable def c4633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe33cfcf30ffb3fec3f8cfef3f8ffe
noncomputable def c4633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4633tl c4633tr
noncomputable def c4633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4633t⟩
theorem c4633tl_closed : every (GhostNGram.checkLocal c4633M c4633S 1) c4633tl.values = true := by
  decide +kernel
theorem c4633tr_closed : every (GhostNGram.checkLocal c4633M c4633S 1) c4633tr.values = true := by
  decide +kernel
theorem c4633t_closed : every (GhostNGram.checkLocal c4633M c4633S 1) c4633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4633tl c4633tr (by decide +kernel) c4633tl_closed c4633tr_closed
noncomputable def c4633 : VerifiedNonhalting4 := ⟨c4633M,
  GhostNGram.check_neverHalts c4633M c4633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4633t_closed)⟩
noncomputable def c4634M : Machine 4 := unpackMachine4 8879844477
noncomputable def c4634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ff8cf30fcf03203c830c00c0c0c03c43f2
noncomputable def c4634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4634t⟩
theorem c4634t_closed : every (GhostNGram.checkLocal c4634M c4634S 1) c4634t.values = true := by
  decide +kernel
noncomputable def c4634 : VerifiedNonhalting4 := ⟨c4634M,
  GhostNGram.check_neverHalts c4634M c4634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4634t_closed)⟩
noncomputable def c4635M : Machine 4 := unpackMachine4 15279844477
noncomputable def c4635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff8cf3f3cf0320ffbc0c00c0c0c03c4ffe
noncomputable def c4635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4635t⟩
theorem c4635t_closed : every (GhostNGram.checkLocal c4635M c4635S 1) c4635t.values = true := by
  decide +kernel
noncomputable def c4635 : VerifiedNonhalting4 := ⟨c4635M,
  GhostNGram.check_neverHalts c4635M c4635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4635t_closed)⟩
noncomputable def c4636M : Machine 4 := unpackMachine4 21679844477
noncomputable def c4636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fcc3303f83fe33cc0f1c0c80cc00c0c0c0f3003e
noncomputable def c4636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4636t⟩
theorem c4636t_closed : every (GhostNGram.checkLocal c4636M c4636S 1) c4636t.values = true := by
  decide +kernel
noncomputable def c4636 : VerifiedNonhalting4 := ⟨c4636M,
  GhostNGram.check_neverHalts c4636M c4636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4636t_closed)⟩
noncomputable def c4637M : Machine 4 := unpackMachine4 1206252477
noncomputable def c4637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f300cc33303cc0fc0ff000c00f033c0c0c
noncomputable def c4637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf0fe0ffb3fe00fb03e0fc43cdc0c80fe
noncomputable def c4637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4637tl c4637tr
noncomputable def c4637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4637t⟩
theorem c4637tl_closed : every (GhostNGram.checkLocal c4637M c4637S 1) c4637tl.values = true := by
  decide +kernel
theorem c4637tr_closed : every (GhostNGram.checkLocal c4637M c4637S 1) c4637tr.values = true := by
  decide +kernel
theorem c4637t_closed : every (GhostNGram.checkLocal c4637M c4637S 1) c4637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4637tl c4637tr (by decide +kernel) c4637tl_closed c4637tr_closed
noncomputable def c4637 : VerifiedNonhalting4 := ⟨c4637M,
  GhostNGram.check_neverHalts c4637M c4637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4637t_closed)⟩
noncomputable def c4638M : Machine 4 := unpackMachine4 1206260477
noncomputable def c4638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ccc3f300310fc0ff000c0c3033c0c0c
noncomputable def c4638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c3f83fecffb03200340cd0f3703e
noncomputable def c4638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4638tl c4638tr
noncomputable def c4638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4638t⟩
theorem c4638tl_closed : every (GhostNGram.checkLocal c4638M c4638S 1) c4638tl.values = true := by
  decide +kernel
theorem c4638tr_closed : every (GhostNGram.checkLocal c4638M c4638S 1) c4638tr.values = true := by
  decide +kernel
theorem c4638t_closed : every (GhostNGram.checkLocal c4638M c4638S 1) c4638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4638tl c4638tr (by decide +kernel) c4638tl_closed c4638tr_closed
noncomputable def c4638 : VerifiedNonhalting4 := ⟨c4638M,
  GhostNGram.check_neverHalts c4638M c4638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4638t_closed)⟩
noncomputable def c4639M : Machine 4 := unpackMachine4 1206268477
noncomputable def c4639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c0cf00fc0c0c
noncomputable def c4639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3fecff80fe0f37032c0fb0fe
noncomputable def c4639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4639tl c4639tr
noncomputable def c4639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4639t⟩
theorem c4639tl_closed : every (GhostNGram.checkLocal c4639M c4639S 1) c4639tl.values = true := by
  decide +kernel
theorem c4639tr_closed : every (GhostNGram.checkLocal c4639M c4639S 1) c4639tr.values = true := by
  decide +kernel
theorem c4639t_closed : every (GhostNGram.checkLocal c4639M c4639S 1) c4639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4639tl c4639tr (by decide +kernel) c4639tl_closed c4639tr_closed
noncomputable def c4639 : VerifiedNonhalting4 := ⟨c4639M,
  GhostNGram.check_neverHalts c4639M c4639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4639t_closed)⟩
noncomputable def c4640M : Machine 4 := unpackMachine4 1206292477
noncomputable def c4640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4f0c3330fcc0fc0ff000c033033c0c0c
noncomputable def c4640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf0fe0ffb3fecfcb03ec0cb332c3cb33e
noncomputable def c4640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4640tl c4640tr
noncomputable def c4640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4640t⟩
theorem c4640tl_closed : every (GhostNGram.checkLocal c4640M c4640S 1) c4640tl.values = true := by
  decide +kernel
theorem c4640tr_closed : every (GhostNGram.checkLocal c4640M c4640S 1) c4640tr.values = true := by
  decide +kernel
theorem c4640t_closed : every (GhostNGram.checkLocal c4640M c4640S 1) c4640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4640tl c4640tr (by decide +kernel) c4640tl_closed c4640tr_closed
noncomputable def c4640 : VerifiedNonhalting4 := ⟨c4640M,
  GhostNGram.check_neverHalts c4640M c4640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4640t_closed)⟩
noncomputable def c4641M : Machine 4 := unpackMachine4 1206300477
noncomputable def c4641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ccc3f30ff000c0cf00fc0c0c
noncomputable def c4641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3fecffb03e0fc43cdc0cb0fe
noncomputable def c4641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4641tl c4641tr
noncomputable def c4641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4641t⟩
theorem c4641tl_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641tl.values = true := by
  decide +kernel
theorem c4641tr_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641tr.values = true := by
  decide +kernel
theorem c4641t_closed : every (GhostNGram.checkLocal c4641M c4641S 1) c4641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4641tl c4641tr (by decide +kernel) c4641tl_closed c4641tr_closed
noncomputable def c4641 : VerifiedNonhalting4 := ⟨c4641M,
  GhostNGram.check_neverHalts c4641M c4641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4641t_closed)⟩
noncomputable def c4642M : Machine 4 := unpackMachine4 1206308477
noncomputable def c4642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320cc83f13f300f10f34c0c3c303f000c0cf03fc0ccc
noncomputable def c4642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff3cff80f333cf33ec3fb3f2c3c83f2c0f83fe
noncomputable def c4642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4642tl c4642tr
noncomputable def c4642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4642t⟩
theorem c4642tl_closed : every (GhostNGram.checkLocal c4642M c4642S 1) c4642tl.values = true := by
  decide +kernel
theorem c4642tr_closed : every (GhostNGram.checkLocal c4642M c4642S 1) c4642tr.values = true := by
  decide +kernel
theorem c4642t_closed : every (GhostNGram.checkLocal c4642M c4642S 1) c4642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4642tl c4642tr (by decide +kernel) c4642tl_closed c4642tr_closed
noncomputable def c4642 : VerifiedNonhalting4 := ⟨c4642M,
  GhostNGram.check_neverHalts c4642M c4642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4642t_closed)⟩
noncomputable def c4643M : Machine 4 := unpackMachine4 1206316477
noncomputable def c4643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3032ccc83f13f300f10f34c0c3c303f000c0cf03fc0ccc
noncomputable def c4643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff3cff833333cf33ec3fb3f2c3c83f2c0f83fe
noncomputable def c4643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4643tl c4643tr
noncomputable def c4643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4643t⟩
theorem c4643tl_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643tl.values = true := by
  decide +kernel
theorem c4643tr_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643tr.values = true := by
  decide +kernel
theorem c4643t_closed : every (GhostNGram.checkLocal c4643M c4643S 1) c4643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4643tl c4643tr (by decide +kernel) c4643tl_closed c4643tr_closed
noncomputable def c4643 : VerifiedNonhalting4 := ⟨c4643M,
  GhostNGram.check_neverHalts c4643M c4643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4643t_closed)⟩
noncomputable def c4644M : Machine 4 := unpackMachine4 1206332477
noncomputable def c4644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3fecffb03e0ff7032c3f80f13330fcc3fc003033c03f030303f1
noncomputable def c4644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4644t⟩
theorem c4644t_closed : every (GhostNGram.checkLocal c4644M c4644S 1) c4644t.values = true := by
  decide +kernel
noncomputable def c4644 : VerifiedNonhalting4 := ⟨c4644M,
  GhostNGram.check_neverHalts c4644M c4644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4644t_closed)⟩
noncomputable def c4645M : Machine 4 := unpackMachine4 1206340477
noncomputable def c4645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1f0c40f13f30ccc0f33fccffc03f03fc0cf000c3c30f3c0c0c
noncomputable def c4645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fff8cf3cffb0fe0ff8ffec0fbffdc0c83fd33f7cfd3ff40fe
noncomputable def c4645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4645tl c4645tr
noncomputable def c4645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4645t⟩
theorem c4645tl_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645tl.values = true := by
  decide +kernel
theorem c4645tr_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645tr.values = true := by
  decide +kernel
theorem c4645t_closed : every (GhostNGram.checkLocal c4645M c4645S 1) c4645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4645tl c4645tr (by decide +kernel) c4645tl_closed c4645tr_closed
noncomputable def c4645 : VerifiedNonhalting4 := ⟨c4645M,
  GhostNGram.check_neverHalts c4645M c4645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4645t_closed)⟩
noncomputable def c4646M : Machine 4 := unpackMachine4 1206348477
noncomputable def c4646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43cc3f300f13fc0c0c00c0cf00fc0ccc
noncomputable def c4646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ffb3fe3ffb0fec0cb03e03f8cfe
noncomputable def c4646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4646tl c4646tr
noncomputable def c4646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4646t⟩
theorem c4646tl_closed : every (GhostNGram.checkLocal c4646M c4646S 1) c4646tl.values = true := by
  decide +kernel
theorem c4646tr_closed : every (GhostNGram.checkLocal c4646M c4646S 1) c4646tr.values = true := by
  decide +kernel
theorem c4646t_closed : every (GhostNGram.checkLocal c4646M c4646S 1) c4646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4646tl c4646tr (by decide +kernel) c4646tl_closed c4646tr_closed
noncomputable def c4646 : VerifiedNonhalting4 := ⟨c4646M,
  GhostNGram.check_neverHalts c4646M c4646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4646t_closed)⟩
noncomputable def c4647M : Machine 4 := unpackMachine4 1206372477
noncomputable def c4647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3fecffb03e0ff7032c3f80f13330fcc3fc003033c03f030303f1
noncomputable def c4647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4647t⟩
theorem c4647t_closed : every (GhostNGram.checkLocal c4647M c4647S 1) c4647t.values = true := by
  decide +kernel
noncomputable def c4647 : VerifiedNonhalting4 := ⟨c4647M,
  GhostNGram.check_neverHalts c4647M c4647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4647t_closed)⟩
noncomputable def c4648M : Machine 4 := unpackMachine4 1206380477
noncomputable def c4648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3fecffb03e0ff7032c3f80f13330fcc3fc003033c03f030303f1
noncomputable def c4648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4648t⟩
theorem c4648t_closed : every (GhostNGram.checkLocal c4648M c4648S 1) c4648t.values = true := by
  decide +kernel
noncomputable def c4648 : VerifiedNonhalting4 := ⟨c4648M,
  GhostNGram.check_neverHalts c4648M c4648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4648t_closed)⟩
noncomputable def c4649M : Machine 4 := unpackMachine4 1206388477
noncomputable def c4649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0cf00fc0c0c
noncomputable def c4649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fe33cf0fec0c83f2c0f83fe
noncomputable def c4649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4649tl c4649tr
noncomputable def c4649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4649t⟩
theorem c4649tl_closed : every (GhostNGram.checkLocal c4649M c4649S 1) c4649tl.values = true := by
  decide +kernel
theorem c4649tr_closed : every (GhostNGram.checkLocal c4649M c4649S 1) c4649tr.values = true := by
  decide +kernel
theorem c4649t_closed : every (GhostNGram.checkLocal c4649M c4649S 1) c4649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4649tl c4649tr (by decide +kernel) c4649tl_closed c4649tr_closed
noncomputable def c4649 : VerifiedNonhalting4 := ⟨c4649M,
  GhostNGram.check_neverHalts c4649M c4649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4649t_closed)⟩
noncomputable def c4650M : Machine 4 := unpackMachine4 1206396477
noncomputable def c4650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c4ff000c0cf00fc0c0c
noncomputable def c4650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fe33cf0fec0c83f2c0f83fe
noncomputable def c4650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4650tl c4650tr
noncomputable def c4650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4650t⟩
theorem c4650tl_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650tl.values = true := by
  decide +kernel
theorem c4650tr_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650tr.values = true := by
  decide +kernel
theorem c4650t_closed : every (GhostNGram.checkLocal c4650M c4650S 1) c4650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4650tl c4650tr (by decide +kernel) c4650tl_closed c4650tr_closed
noncomputable def c4650 : VerifiedNonhalting4 := ⟨c4650M,
  GhostNGram.check_neverHalts c4650M c4650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4650t_closed)⟩
noncomputable def c4651M : Machine 4 := unpackMachine4 1209452477
noncomputable def c4651tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cccf3300cc00c0c0cf0330cc
noncomputable def c4651tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f13f33fcc03c4cf1
noncomputable def c4651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c4651tll c4651tlr
noncomputable def c4651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfffe33cf3fec3f83fe3ffb03ec0c803e3f37ff10f373cdff340fe
noncomputable def c4651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4651tl c4651tr
noncomputable def c4651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4651t⟩
theorem c4651tll_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651tll.values = true := by
  decide +kernel
theorem c4651tlr_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651tlr.values = true := by
  decide +kernel
theorem c4651tl_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c4651tll c4651tlr (by decide +kernel) c4651tll_closed c4651tlr_closed
theorem c4651tr_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651tr.values = true := by
  decide +kernel
theorem c4651t_closed : every (GhostNGram.checkLocal c4651M c4651S 1) c4651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4651tl c4651tr (by decide +kernel) c4651tl_closed c4651tr_closed
noncomputable def c4651 : VerifiedNonhalting4 := ⟨c4651M,
  GhostNGram.check_neverHalts c4651M c4651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4651t_closed)⟩
noncomputable def c4652M : Machine 4 := unpackMachine4 1209460477
noncomputable def c4652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc4cf103c70f1f3c7fccf330fccf03003030c0c0c3330031
noncomputable def c4652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfffe33cf3fec3f83fe3ffb0323f37fcd0f3400d03370cdcf3703e
noncomputable def c4652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4652tl c4652tr
noncomputable def c4652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4652t⟩
theorem c4652tl_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652tl.values = true := by
  decide +kernel
theorem c4652tr_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652tr.values = true := by
  decide +kernel
theorem c4652t_closed : every (GhostNGram.checkLocal c4652M c4652S 1) c4652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4652tl c4652tr (by decide +kernel) c4652tl_closed c4652tr_closed
noncomputable def c4652 : VerifiedNonhalting4 := ⟨c4652M,
  GhostNGram.check_neverHalts c4652M c4652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4652t_closed)⟩
noncomputable def c4653M : Machine 4 := unpackMachine4 1209468477
noncomputable def c4653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc7ccc3f33c0c00c0c0c3333fcc
noncomputable def c4653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3cff8ffefff80fec3fb0323f37fcdc0f83fe
noncomputable def c4653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4653tl c4653tr
noncomputable def c4653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4653t⟩
theorem c4653tl_closed : every (GhostNGram.checkLocal c4653M c4653S 1) c4653tl.values = true := by
  decide +kernel
theorem c4653tr_closed : every (GhostNGram.checkLocal c4653M c4653S 1) c4653tr.values = true := by
  decide +kernel
theorem c4653t_closed : every (GhostNGram.checkLocal c4653M c4653S 1) c4653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4653tl c4653tr (by decide +kernel) c4653tl_closed c4653tr_closed
noncomputable def c4653 : VerifiedNonhalting4 := ⟨c4653M,
  GhostNGram.check_neverHalts c4653M c4653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4653t_closed)⟩
noncomputable def c4654M : Machine 4 := unpackMachine4 1209492477
noncomputable def c4654tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c00c0330303030c
noncomputable def c4654tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3fc7ff10f37cf1ff300f133c43f1
noncomputable def c4654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4654tll c4654tlr
noncomputable def c4654trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fecfcb03eccfb0f2c0cb33203c83f2
noncomputable def c4654trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf3cff8ffefffbcf3
noncomputable def c4654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c4654trl c4654trr
noncomputable def c4654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4654tl c4654tr
noncomputable def c4654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4654t⟩
theorem c4654tll_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654tll.values = true := by
  decide +kernel
theorem c4654tlr_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654tlr.values = true := by
  decide +kernel
theorem c4654tl_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4654tll c4654tlr (by decide +kernel) c4654tll_closed c4654tlr_closed
theorem c4654trl_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654trl.values = true := by
  decide +kernel
theorem c4654trr_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654trr.values = true := by
  decide +kernel
theorem c4654tr_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c4654trl c4654trr (by decide +kernel) c4654trl_closed c4654trr_closed
theorem c4654t_closed : every (GhostNGram.checkLocal c4654M c4654S 1) c4654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4654tl c4654tr (by decide +kernel) c4654tl_closed c4654tr_closed
noncomputable def c4654 : VerifiedNonhalting4 := ⟨c4654M,
  GhostNGram.check_neverHalts c4654M c4654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4654t_closed)⟩
noncomputable def c4655M : Machine 4 := unpackMachine4 1209500477
noncomputable def c4655tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c4655tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd30343f13fc7ff103c4cf1ff300310cc7cf1
noncomputable def c4655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4655tll c4655tlr
noncomputable def c4655trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfcbfcdc0cb33203343cd0c34f0dfc34fcd
noncomputable def c4655trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3cff8ffeccfb0fe0ffbffe
noncomputable def c4655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4655trl c4655trr
noncomputable def c4655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4655tl c4655tr
noncomputable def c4655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4655t⟩
theorem c4655tll_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655tll.values = true := by
  decide +kernel
theorem c4655tlr_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655tlr.values = true := by
  decide +kernel
theorem c4655tl_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4655tll c4655tlr (by decide +kernel) c4655tll_closed c4655tlr_closed
theorem c4655trl_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655trl.values = true := by
  decide +kernel
theorem c4655trr_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655trr.values = true := by
  decide +kernel
theorem c4655tr_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4655trl c4655trr (by decide +kernel) c4655trl_closed c4655trr_closed
theorem c4655t_closed : every (GhostNGram.checkLocal c4655M c4655S 1) c4655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4655tl c4655tr (by decide +kernel) c4655tl_closed c4655tr_closed
noncomputable def c4655 : VerifiedNonhalting4 := ⟨c4655M,
  GhostNGram.check_neverHalts c4655M c4655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4655t_closed)⟩
noncomputable def c4656M : Machine 4 := unpackMachine4 1209508477
noncomputable def c4656tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc3f33fcc3c33f0c00c0c0cf030ccc
noncomputable def c4656tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdffc40cdf3c43f13fc4ccd
noncomputable def c4656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4656tll c4656tlr
noncomputable def c4656trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf833eccf8f3e0fcb3f20ccb332c3cb03e
noncomputable def c4656trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fff80f30ffb3fe3ff8cf3
noncomputable def c4656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4656trl c4656trr
noncomputable def c4656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4656tl c4656tr
noncomputable def c4656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4656t⟩
theorem c4656tll_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656tll.values = true := by
  decide +kernel
theorem c4656tlr_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656tlr.values = true := by
  decide +kernel
theorem c4656tl_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4656tll c4656tlr (by decide +kernel) c4656tll_closed c4656tlr_closed
theorem c4656trl_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656trl.values = true := by
  decide +kernel
theorem c4656trr_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656trr.values = true := by
  decide +kernel
theorem c4656tr_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4656trl c4656trr (by decide +kernel) c4656trl_closed c4656trr_closed
theorem c4656t_closed : every (GhostNGram.checkLocal c4656M c4656S 1) c4656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4656tl c4656tr (by decide +kernel) c4656tl_closed c4656tr_closed
noncomputable def c4656 : VerifiedNonhalting4 := ⟨c4656M,
  GhostNGram.check_neverHalts c4656M c4656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4656t_closed)⟩
noncomputable def c4657M : Machine 4 := unpackMachine4 1209532477
noncomputable def c4657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c7ccc3f33c0c00c0c0c3333fcc
noncomputable def c4657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3cff8ffefffb03ec3fbffd0ff4ffdc0c83fe
noncomputable def c4657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4657tl c4657tr
noncomputable def c4657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4657t⟩
theorem c4657tl_closed : every (GhostNGram.checkLocal c4657M c4657S 1) c4657tl.values = true := by
  decide +kernel
theorem c4657tr_closed : every (GhostNGram.checkLocal c4657M c4657S 1) c4657tr.values = true := by
  decide +kernel
theorem c4657t_closed : every (GhostNGram.checkLocal c4657M c4657S 1) c4657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4657tl c4657tr (by decide +kernel) c4657tl_closed c4657tr_closed
noncomputable def c4657 : VerifiedNonhalting4 := ⟨c4657M,
  GhostNGram.check_neverHalts c4657M c4657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4657t_closed)⟩
noncomputable def c4658M : Machine 4 := unpackMachine4 1209540477
noncomputable def c4658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff10fc4ff133c7c3103c7cf13f30cccf330c0c00c3c30f033fcc
noncomputable def c4658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ff83fecffbffec0fbffdc0c83fd33f7cfd3ff70fe
noncomputable def c4658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4658tl c4658tr
noncomputable def c4658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4658t⟩
theorem c4658tl_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658tl.values = true := by
  decide +kernel
theorem c4658tr_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658tr.values = true := by
  decide +kernel
theorem c4658t_closed : every (GhostNGram.checkLocal c4658M c4658S 1) c4658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4658tl c4658tr (by decide +kernel) c4658tl_closed c4658tr_closed
noncomputable def c4658 : VerifiedNonhalting4 := ⟨c4658M,
  GhostNGram.check_neverHalts c4658M c4658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4658t_closed)⟩
noncomputable def c4659M : Machine 4 := unpackMachine4 1209548477
noncomputable def c4659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc7ccc3f33c0c00c0c0c3333fcc
noncomputable def c4659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccffe0ffb3fefffb0fe33fb0323ff7ffdc0fbcfe
noncomputable def c4659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4659tl c4659tr
noncomputable def c4659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4659t⟩
theorem c4659tl_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659tl.values = true := by
  decide +kernel
theorem c4659tr_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659tr.values = true := by
  decide +kernel
theorem c4659t_closed : every (GhostNGram.checkLocal c4659M c4659S 1) c4659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4659tl c4659tr (by decide +kernel) c4659tl_closed c4659tr_closed
noncomputable def c4659 : VerifiedNonhalting4 := ⟨c4659M,
  GhostNGram.check_neverHalts c4659M c4659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4659t_closed)⟩
noncomputable def c4660M : Machine 4 := unpackMachine4 1209572477
noncomputable def c4660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7fcc03c7cf10f30cccf330c0c00c03f0f030fcc
noncomputable def c4660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccffe0ffb3fefffb03e03fbffd0ff4ffdc0cb0fe
noncomputable def c4660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4660tl c4660tr
noncomputable def c4660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4660t⟩
theorem c4660tl_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660tl.values = true := by
  decide +kernel
theorem c4660tr_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660tr.values = true := by
  decide +kernel
theorem c4660t_closed : every (GhostNGram.checkLocal c4660M c4660S 1) c4660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4660tl c4660tr (by decide +kernel) c4660tl_closed c4660tr_closed
noncomputable def c4660 : VerifiedNonhalting4 := ⟨c4660M,
  GhostNGram.check_neverHalts c4660M c4660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4660t_closed)⟩
noncomputable def c4661M : Machine 4 := unpackMachine4 1209580477
noncomputable def c4661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c7ccc3f33c0c00c0c0c3333fcc
noncomputable def c4661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3cff8ffefffb03ec3fbffd0ff4ffdc0c83fe
noncomputable def c4661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4661tl c4661tr
noncomputable def c4661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4661t⟩
theorem c4661tl_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661tl.values = true := by
  decide +kernel
theorem c4661tr_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661tr.values = true := by
  decide +kernel
theorem c4661t_closed : every (GhostNGram.checkLocal c4661M c4661S 1) c4661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4661tl c4661tr (by decide +kernel) c4661tl_closed c4661tr_closed
noncomputable def c4661 : VerifiedNonhalting4 := ⟨c4661M,
  GhostNGram.check_neverHalts c4661M c4661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4661t_closed)⟩
noncomputable def c4662M : Machine 4 := unpackMachine4 1209588477
noncomputable def c4662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc7ccc3f33c0c00c0c0c3333fcc
noncomputable def c4662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf30fcfffecff8ffe33cf03ec3fb0323ff7ffd0fc83fe
noncomputable def c4662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4662tl c4662tr
noncomputable def c4662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4662t⟩
theorem c4662tl_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662tl.values = true := by
  decide +kernel
theorem c4662tr_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662tr.values = true := by
  decide +kernel
theorem c4662t_closed : every (GhostNGram.checkLocal c4662M c4662S 1) c4662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4662tl c4662tr (by decide +kernel) c4662tl_closed c4662tr_closed
noncomputable def c4662 : VerifiedNonhalting4 := ⟨c4662M,
  GhostNGram.check_neverHalts c4662M c4662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4662t_closed)⟩
noncomputable def c4663M : Machine 4 := unpackMachine4 1212644477
noncomputable def c4663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cf03200c0c0c03c43f2
noncomputable def c4663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4663t⟩
theorem c4663t_closed : every (GhostNGram.checkLocal c4663M c4663S 1) c4663t.values = true := by
  decide +kernel
noncomputable def c4663 : VerifiedNonhalting4 := ⟨c4663M,
  GhostNGram.check_neverHalts c4663M c4663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4663t_closed)⟩
noncomputable def c4664M : Machine 4 := unpackMachine4 1215844477
noncomputable def c4664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cf03200c0c0c03c43f2
noncomputable def c4664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4664t⟩
theorem c4664t_closed : every (GhostNGram.checkLocal c4664M c4664S 1) c4664t.values = true := by
  decide +kernel
noncomputable def c4664 : VerifiedNonhalting4 := ⟨c4664M,
  GhostNGram.check_neverHalts c4664M c4664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4664t_closed)⟩
noncomputable def c4665M : Machine 4 := unpackMachine4 2518244477
noncomputable def c4665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00e33cc0f100c0c0c0333032
noncomputable def c4665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4665t⟩
theorem c4665t_closed : every (GhostNGram.checkLocal c4665M c4665S 1) c4665t.values = true := by
  decide +kernel
noncomputable def c4665 : VerifiedNonhalting4 := ⟨c4665M,
  GhostNGram.check_neverHalts c4665M c4665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4665t_closed)⟩
noncomputable def c4666M : Machine 4 := unpackMachine4 3779052477
noncomputable def c4666t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc03cf003cc30f300fcc00cd000c8300c000c0000c003c4c032
noncomputable def c4666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c4666t⟩
theorem c4666t_closed : every (GhostNGram.checkLocal c4666M c4666S 2) c4666t.values = true := by
  decide +kernel
noncomputable def c4666 : VerifiedNonhalting4 := ⟨c4666M,
  GhostNGram.check_neverHalts c4666M c4666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4666t_closed)⟩
noncomputable def c4667M : Machine 4 := unpackMachine4 3779060477
noncomputable def c4667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0cdc0c8cf300c40f100c0c30303000d
noncomputable def c4667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4667t⟩
theorem c4667t_closed : every (GhostNGram.checkLocal c4667M c4667S 1) c4667t.values = true := by
  decide +kernel
noncomputable def c4667 : VerifiedNonhalting4 := ⟨c4667M,
  GhostNGram.check_neverHalts c4667M c4667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4667t_closed)⟩
noncomputable def c4668M : Machine 4 := unpackMachine4 3779076477
noncomputable def c4668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f03233cc00f00c40f100c0c3030300cd
noncomputable def c4668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4668t⟩
theorem c4668t_closed : every (GhostNGram.checkLocal c4668M c4668S 1) c4668t.values = true := by
  decide +kernel
noncomputable def c4668 : VerifiedNonhalting4 := ⟨c4668M,
  GhostNGram.check_neverHalts c4668M c4668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4668t_closed)⟩
noncomputable def c4669M : Machine 4 := unpackMachine4 3779092477
noncomputable def c4669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cfcfcb332c3c8cf30f340f10334c0c00c03303c33032
noncomputable def c4669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4669t⟩
theorem c4669t_closed : every (GhostNGram.checkLocal c4669M c4669S 1) c4669t.values = true := by
  decide +kernel
noncomputable def c4669 : VerifiedNonhalting4 := ⟨c4669M,
  GhostNGram.check_neverHalts c4669M c4669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4669t_closed)⟩
noncomputable def c4670M : Machine 4 := unpackMachine4 3779132477
noncomputable def c4670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cfc0c8cf303c403030300fd
noncomputable def c4670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4670t⟩
theorem c4670t_closed : every (GhostNGram.checkLocal c4670M c4670S 1) c4670t.values = true := by
  decide +kernel
noncomputable def c4670 : VerifiedNonhalting4 := ⟨c4670M,
  GhostNGram.check_neverHalts c4670M c4670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4670t_closed)⟩
noncomputable def c4671M : Machine 4 := unpackMachine4 3779140477
noncomputable def c4671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4c3df0f7c3100c3c3030300f1
noncomputable def c4671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf333f7cfdc0cbcf3
noncomputable def c4671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4671tl c4671tr
noncomputable def c4671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4671t⟩
theorem c4671tl_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671tl.values = true := by
  decide +kernel
theorem c4671tr_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671tr.values = true := by
  decide +kernel
theorem c4671t_closed : every (GhostNGram.checkLocal c4671M c4671S 1) c4671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4671tl c4671tr (by decide +kernel) c4671tl_closed c4671tr_closed
noncomputable def c4671 : VerifiedNonhalting4 := ⟨c4671M,
  GhostNGram.check_neverHalts c4671M c4671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4671t_closed)⟩
noncomputable def c4672M : Machine 4 := unpackMachine4 3779156477
noncomputable def c4672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3ccf3c3f7032303c0f1c3c4c0c00c0c30c0c40fd
noncomputable def c4672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4672t⟩
theorem c4672t_closed : every (GhostNGram.checkLocal c4672M c4672S 1) c4672t.values = true := by
  decide +kernel
noncomputable def c4672 : VerifiedNonhalting4 := ⟨c4672M,
  GhostNGram.check_neverHalts c4672M c4672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4672t_closed)⟩
noncomputable def c4673M : Machine 4 := unpackMachine4 5078244477
noncomputable def c4673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf0f3b3f20338cf3ccc80f1c0c8c0c00c03303c330f2
noncomputable def c4673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4673t⟩
theorem c4673t_closed : every (GhostNGram.checkLocal c4673M c4673S 1) c4673t.values = true := by
  decide +kernel
noncomputable def c4673 : VerifiedNonhalting4 := ⟨c4673M,
  GhostNGram.check_neverHalts c4673M c4673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4673t_closed)⟩
noncomputable def c4674M : Machine 4 := unpackMachine4 5094244477
noncomputable def c4674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf03f8cf303c40303033032
noncomputable def c4674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4674t⟩
theorem c4674t_closed : every (GhostNGram.checkLocal c4674M c4674S 1) c4674t.values = true := by
  decide +kernel
noncomputable def c4674 : VerifiedNonhalting4 := ⟨c4674M,
  GhostNGram.check_neverHalts c4674M c4674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4674t_closed)⟩
noncomputable def c4675M : Machine 4 := unpackMachine4 8899044477
noncomputable def c4675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3cfc3cb3f233cc0f1c0c8c0c00c03303c33332
noncomputable def c4675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4675t⟩
theorem c4675t_closed : every (GhostNGram.checkLocal c4675M c4675S 1) c4675t.values = true := by
  decide +kernel
noncomputable def c4675 : VerifiedNonhalting4 := ⟨c4675M,
  GhostNGram.check_neverHalts c4675M c4675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4675t_closed)⟩
noncomputable def c4676M : Machine 4 := unpackMachine4 10179060477
noncomputable def c4676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3cf0f3400d03370320cc4c0c00c4cf000c0c303fc00f1
noncomputable def c4676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4676t⟩
theorem c4676t_closed : every (GhostNGram.checkLocal c4676M c4676S 1) c4676t.values = true := by
  decide +kernel
noncomputable def c4676 : VerifiedNonhalting4 := ⟨c4676M,
  GhostNGram.check_neverHalts c4676M c4676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4676t_closed)⟩
noncomputable def c4677M : Machine 4 := unpackMachine4 10179092477
noncomputable def c4677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccf33fcf0f2c0cb332cfc80f13c303313fc00300cc0cf030303cd
noncomputable def c4677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4677t⟩
theorem c4677t_closed : every (GhostNGram.checkLocal c4677M c4677S 1) c4677t.values = true := by
  decide +kernel
noncomputable def c4677 : VerifiedNonhalting4 := ⟨c4677M,
  GhostNGram.check_neverHalts c4677M c4677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4677t_closed)⟩
noncomputable def c4678M : Machine 4 := unpackMachine4 10179108477
noncomputable def c4678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c4678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f33fcc0f3cccb0f2cfc8cf3
noncomputable def c4678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4678tl c4678tr
noncomputable def c4678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4678t⟩
theorem c4678tl_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678tl.values = true := by
  decide +kernel
theorem c4678tr_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678tr.values = true := by
  decide +kernel
theorem c4678t_closed : every (GhostNGram.checkLocal c4678M c4678S 1) c4678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4678tl c4678tr (by decide +kernel) c4678tl_closed c4678tr_closed
noncomputable def c4678 : VerifiedNonhalting4 := ⟨c4678M,
  GhostNGram.check_neverHalts c4678M c4678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4678t_closed)⟩
noncomputable def c4679M : Machine 4 := unpackMachine4 10179140477
noncomputable def c4679t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf300c830f30cff4f0fdfc3f40ffd003c7f03103cc433f0000c3f0300c033f03d
noncomputable def c4679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4679t⟩
theorem c4679t_closed : every (GhostNGram.checkLocal c4679M c4679S 2) c4679t.values = true := by
  decide +kernel
noncomputable def c4679 : VerifiedNonhalting4 := ⟨c4679M,
  GhostNGram.check_neverHalts c4679M c4679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4679t_closed)⟩
noncomputable def c4680M : Machine 4 := unpackMachine4 10179188477
noncomputable def c4680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cfc0c83f233cc33103c4ff000c0cf030303fd
noncomputable def c4680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4680t⟩
theorem c4680t_closed : every (GhostNGram.checkLocal c4680M c4680S 1) c4680t.values = true := by
  decide +kernel
noncomputable def c4680 : VerifiedNonhalting4 := ⟨c4680M,
  GhostNGram.check_neverHalts c4680M c4680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4680t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
