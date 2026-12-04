import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part149
noncomputable def c1033M : Machine 4 := unpackMachine4 10332948637
noncomputable def c1033tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1334aeabab005d2000e6b0174ad999ac4cd201aeac0002800048c0000000060005480001804cd20000602e99800048c
noncomputable def c1033tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e99d56c4e4002eccad35000bad8e4d4ba6635b13900032d8eac005d355b32e0003006bac0000cccaeb0000b806b4d4
noncomputable def c1033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100006284472) c1033tll c1033tlr
noncomputable def c1033trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6b816ba6635d5696e99d5755a5002eb66569400280035a5000035d6e640006575b990000c756e66e9980035a5
noncomputable def c1033trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2f55b1c9c00031d0303002e35b1c9c0000d7030305d2baad938000332b85e0000b63a1780006570303
noncomputable def c1033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99992647246) c1033trl c1033trr
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb666aba8d755b1d55b06b6332b5d5601ac0018000), (unpackWindows 5 3 5 0x17ba660ba40028000), c1033t⟩
theorem c1033tll_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tll.values = true := by
  decide +kernel
theorem c1033tlr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tlr.values = true := by
  decide +kernel
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100006284472) c1033tll c1033tlr (by decide +kernel) c1033tll_closed c1033tlr_closed
theorem c1033trl_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033trl.values = true := by
  decide +kernel
theorem c1033trr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033trr.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99992647246) c1033trl c1033trr (by decide +kernel) c1033trl_closed c1033trr_closed
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 11612948637
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff3cfc3ff3f3cf0f0f3c33f3ff0f3c03f0fcc0030f0c033003c0c3c
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f0c0c00ff03ffce0f38fce3ff43f133f7cfdfff4003
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 14172948637
noncomputable def c1035tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4cdf9ae6ac0177e6b9ab04cdebae6ac1337806bab005de01aeac0177aeb9ab04cd2000e6b2699800048cba6600012313348000180000000006000548000180000a000123017480039ac
noncomputable def c1035tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5d235d6791334d7359e4002f9ae5352699e6b94d4ba679ae53513348d759e4ba66bae535000b806b4d49a66bae5352699806b4d4000cbae6b0000366b9ac0ba6601ad35000baeb94d4
noncomputable def c1035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805747392) c1035tll c1035tlr
noncomputable def c1035trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ae059334806b64eba675cd72f400b8d75cbd9a675cd72f400bd735cbd9a6635d72f669980035a5ba66000d6940005735b990000000ca040000d75b99000a000d696e998d75cbd
noncomputable def c1035trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xba675cb1e9c00bd72c7a7002e35b1e9e6998d6c7a7ba6635b1e9e699d72c7a7000035c0c0c0002eb985e00019ae6179334e6b964e4cd2bae5938174aeb964e05d39ae59380005730303
noncomputable def c1035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99992647246) c1035trl c1035trr
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100083653092) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae575cd7351aea01ac0018000), (unpackWindows 7 3 5 0x5ee99cd3305d299a40028000), c1035t⟩
theorem c1035tll_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tll.values = true := by
  decide +kernel
theorem c1035tlr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tlr.values = true := by
  decide +kernel
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805747392) c1035tll c1035tlr (by decide +kernel) c1035tll_closed c1035tlr_closed
theorem c1035trl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035trl.values = true := by
  decide +kernel
theorem c1035trr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035trr.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99992647246) c1035trl c1035trr (by decide +kernel) c1035trl_closed c1035trr_closed
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100083653092) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 15452948637
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf1f3f0ffcfff0c3cf0f00f000c3c300fc0cfc
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fff383030cffcfd0f3bff10fc4ff133f4fce
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 18012948637
noncomputable def c1037tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03f0f0fccc0f3f03c303f0c3f0f0fc3f030000c0f03000fc0303c
noncomputable def c1037tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f73ff13ffc7fff1003c40ff10cff0f3fcfcff03ff1
noncomputable def c1037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c1037tll c1037tlr
noncomputable def c1037trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0cff03fcf380f030fc0c33ceccf38c3cefc3f403cef0f38f3ce
noncomputable def c1037trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcffcf3f0fcff3f3ffcf0c0f3f0cf0f33c33cf0ccf3f
noncomputable def c1037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261891) c1037trl c1037trr
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1037t⟩
theorem c1037tll_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tll.values = true := by
  decide +kernel
theorem c1037tlr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tlr.values = true := by
  decide +kernel
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c1037tll c1037tlr (by decide +kernel) c1037tll_closed c1037tlr_closed
theorem c1037trl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trl.values = true := by
  decide +kernel
theorem c1037trr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037trr.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261891) c1037trl c1037trr (by decide +kernel) c1037trl_closed c1037trr_closed
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 20572948637
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfcfcf3c3c3cf00fcffc3cf00fc3f3000c3c3003c0c3c
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0c0cfceff3833ffff7cfd3ff43f1fff00f133f43ce
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part149
