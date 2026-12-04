import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1257M : Machine 4 := unpackMachine4 7720317237
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff13fc33ff0c3c0c7c3f003c3003f0000c3f03030fc03f0c
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cf3cffbf3fe0cf3ff0320c0f8f0fd3ffc7fff1fc3f433fe
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 7720317257
noncomputable def c1258tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c33c30c03c33030c000c3f03000c30c30c
noncomputable def c1258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c4f031003c4ff0cf3c303f0ccfc33ff0c
noncomputable def c1258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c1258tll c1258tlr
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3f33cf3cf3f30cfcc3f830cf0cf3c303efc3f7f0323c0f703f130fc7c3f13c3f430fe
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1258t⟩
theorem c1258tll_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tll.values = true := by
  decide +kernel
theorem c1258tlr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tlr.values = true := by
  decide +kernel
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c1258tll c1258tlr (by decide +kernel) c1258tll_closed c1258tlr_closed
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 7720317277
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1cc0c4f0310c330ff0cffc3330cc0fc30cf0cf3c300f0c000c3f030c3c333f0c
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cf0cf3cc03e0c0fb33cf30fc803f2c0fc8f0323c3f7f0fdfc0cbc3f2
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 7720317337
noncomputable def c1260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3000c3033c0cfcc3cf000c3c300cc3ff0
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c7cf1ffc7c31fc33cccff33f31
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1260tll c1260tlr
noncomputable def c1260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffcbffd33f7cfd3ff7c32
noncomputable def c1260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe3cfbf3ef3f8ccf
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1260t⟩
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tll.values = true := by
  decide +kernel
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tlr.values = true := by
  decide +kernel
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260trl.values = true := by
  decide +kernel
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260trr.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 7720317377
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6aea000d7040068e6e5d90000000ca04a92800399d5a4a000e675abc800384c01520000a040028e6eb240000000060125380001805d5639bac92ab48000281
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15201cdc5eab48073717ab5601cf2e80d58070ae6ab5601c2b980004dd66966aeb3759ab8002800048e2a4a0000e0969280003825d5600012380d58073cba
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603782763993) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe639b80018000), (unpackWindows 12 3 5 0x6aeabab4006aeabab5606aeab480a95a4a54940028000), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603782763993) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 7720317397
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x41832812a4a000de75355be6f9b001520000a040000003281000a37b2090002cdec8240000000060125380001800000c830601355806f9b0
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x152f9bd95ca9acdec5c2015201bd85c0003d90617000a0001238002b20c48e2a6b37cdeb4054bd90ab12a4a0000e08a9a8dec5c2
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728682674093) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26f98df37b20f9bc037b20c9bd837b00018000), (unpackWindows 5 3 5 0x1535015254940028000), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728682674093) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 7720317457
noncomputable def c1263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3c3c0cf0f3cfcc3cf000c3c300cc3ff0
noncomputable def c1263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c4ff1ffc40f1fff3c31fcc4cf1
noncomputable def c1263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1263tll c1263tlr
noncomputable def c1263trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffcbffd33f7cfd3ff7c32
noncomputable def c1263trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe3cfbf3ef3f8ccf
noncomputable def c1263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1263trl c1263trr
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1263t⟩
theorem c1263tll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tll.values = true := by
  decide +kernel
theorem c1263tlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlr.values = true := by
  decide +kernel
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1263tll c1263tlr (by decide +kernel) c1263tll_closed c1263tlr_closed
theorem c1263trl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trl.values = true := by
  decide +kernel
theorem c1263trr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trr.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1263trl c1263trr (by decide +kernel) c1263trl_closed c1263trr_closed
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 7720317477
noncomputable def c1264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3c3c0cf0f3cfcc3cf000c3c300cc3ff0
noncomputable def c1264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1264tll c1264tlr
noncomputable def c1264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3c8ff2ffcbf323ff7ffdf0c8cf2
noncomputable def c1264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe3cfbf3ef3f8ccf
noncomputable def c1264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1264trl c1264trr
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1264t⟩
theorem c1264tll_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tll.values = true := by
  decide +kernel
theorem c1264tlr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tlr.values = true := by
  decide +kernel
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1264tll c1264tlr (by decide +kernel) c1264tll_closed c1264tlr_closed
theorem c1264trl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264trl.values = true := by
  decide +kernel
theorem c1264trr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264trr.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1264trl c1264trr (by decide +kernel) c1264trl_closed c1264trr_closed
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 7720317537
noncomputable def c1265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf03f0ffc3c3cfcc00f000c3c300cc3cf0
noncomputable def c1265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7c31fcc40f10ff0ffc03f0cfcf3f3ffc
noncomputable def c1265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1265tll c1265tlr
noncomputable def c1265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff230fbc32fccbcf2f3f4ffdf0f7f3d33f7ffd
noncomputable def c1265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cff3f8ffe3cfbf3e33fbffe
noncomputable def c1265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1265trl c1265trr
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1265t⟩
theorem c1265tll_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tll.values = true := by
  decide +kernel
theorem c1265tlr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tlr.values = true := by
  decide +kernel
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1265tll c1265tlr (by decide +kernel) c1265tll_closed c1265tlr_closed
theorem c1265trl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265trl.values = true := by
  decide +kernel
theorem c1265trr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265trr.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1265trl c1265trr (by decide +kernel) c1265trl_closed c1265trr_closed
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 7720317577
noncomputable def c1266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c1266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f4c3df0f4f3d03c7cf1fff3c31fcc7ff1
noncomputable def c1266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1266tll c1266tlr
noncomputable def c1266trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcfbff230fbc3efcc80f23ff7ffdf0cbcf2
noncomputable def c1266trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcffff80cf33fbcfe3ff8ccf
noncomputable def c1266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1266trl c1266trr
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1266t⟩
theorem c1266tll_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tll.values = true := by
  decide +kernel
theorem c1266tlr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tlr.values = true := by
  decide +kernel
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1266tll c1266tlr (by decide +kernel) c1266tll_closed c1266tlr_closed
theorem c1266trl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266trl.values = true := by
  decide +kernel
theorem c1266trr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266trr.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1266trl c1266trr (by decide +kernel) c1266trl_closed c1266trr_closed
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 9000317337
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a0328100012dc8a040548000281017abcca9b0002e654b740000000ca052d78f325d04b5ebcc974000052d018000000000601253800018000012a5a05005e8f32a6c
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1996e45c054c979937000b996fb28a96e6547da015201e645ca928000382000a0001238a96e64bcbd000a3ccb694002af32da501532a59b04002d2d048e
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726520577181) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1996e4bc8079952d99517990f32a5a1992c0018000), (unpackWindows 5 3 5 0x152d015254940028000), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726520577181) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 9000317357
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a4a000de740028dea8a50000000ca0400031ea2810000a8a8a04059b18c63c016637a9910059bd4c63c0000000060125380001800166a6318f00548000281
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x318f5170000f54545c002bd519aa015201bd45c000298f517000a0001238002a98f9aa000aa631f34002b18c7cd2a4a0000e08002b18f9aa
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735365069) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ea8b18f531e01bd8c6298c7a9837a80018000), (unpackWindows 4 3 5 0x15254940028000), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735365069) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 9000317377
noncomputable def c1269tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa92800389d5a4a000e274000000328101520000a066b480002810000cab0a066bb8e2c754016ecab1d526bb8003744000000006012538000180016e38b1d526bbb2ac754
noncomputable def c1269tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a4a0000e096928000382000acab2b34b35b2acacd5cd6cab2b366b98e2c5b90166cab16e66b980035b92cd638b2a957358e2caa5016638b16e66b9b2ac5b9
noncomputable def c1269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685951653) c1269tll c1269tlr
noncomputable def c1269trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5cd601ba778002c58e9de2cd75656ec9735d595bb22cd601ba778b35c595bb25cd71656ec97358071bb25cd60001238b358071bb2000b1656ec8002d595bb2
noncomputable def c1269trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16756558be6b9d59562f0001565585c059c59562f9ae716558bc05480716179ad201c585cb35d58e9de5cd7163a778002d58e9de5cd7563a7780004595617
noncomputable def c1269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770348476894) c1269trl c1269trr
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x156562ca8071655838b00018000), (unpackWindows 10 3 5 0x26b980b35cd659ae6b480a95a4a54940028000), c1269t⟩
theorem c1269tll_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tll.values = true := by
  decide +kernel
theorem c1269tlr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tlr.values = true := by
  decide +kernel
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685951653) c1269tll c1269tlr (by decide +kernel) c1269tll_closed c1269tlr_closed
theorem c1269trl_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269trl.values = true := by
  decide +kernel
theorem c1269trr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269trr.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770348476894) c1269trl c1269trr (by decide +kernel) c1269trl_closed c1269trr_closed
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 9000317477
noncomputable def c1270tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xabd20000a040000003281016a38b1f32afa8e2c7cc01520000a06afaaa2a7c4016ac9a9f12afa80037c4000000006012538000180016aa8a9f12afab26a7c4
noncomputable def c1270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d5ec9aa355f57b26a8d52d5ea8aa355f57aa2a8d5000ac9aa354b578e2c9a57d5e38b2695e92800389d0000c9b0a04a92800389d000a38b2694002aa2a8d5
noncomputable def c1270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44221057) c1270tll c1270tlr
noncomputable def c1270trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7d5e01c6ac8002c551ab22d5f164eaa9f57c593aaa2d5e01c6ac9f57c551aaa2d5f3546aa9f57800048e7a4a0000e08002800048e2d5f1546aa9f57cd51aaa
noncomputable def c1270trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16b164d4feafac59353fabeb15454fc05acd5153fabeb35454fc0004d516170001164d85eaf48071617000b164eac805480716170001154585c05ac55153f
noncomputable def c1270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752163506) c1270trl c1270trr
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726520562562) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x45939aa315440388e2c64d4a8a80018000), (unpackWindows 10 3 5 0x2afa80b57d5e5abeaf480a97a4a54940028000), c1270t⟩
theorem c1270tll_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tll.values = true := by
  decide +kernel
theorem c1270tlr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlr.values = true := by
  decide +kernel
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44221057) c1270tll c1270tlr (by decide +kernel) c1270tll_closed c1270tlr_closed
theorem c1270trl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trl.values = true := by
  decide +kernel
theorem c1270trr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trr.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752163506) c1270trl c1270trr (by decide +kernel) c1270trl_closed c1270trr_closed
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726520562562) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 9000317557
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a4a000de740028dea8a50000000ca0400035ea2810000a8a8a04059b5ad6bc016637a9b10059bd4d6bc0000000060125380001800166a6b5af00548000281
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35af5170000f54545c002bd519aa015201bd45c00029af517000a0001238002a9af9aa000aa6b5f34002b5ad7cd2a4a0000e08002b5af9aa
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735369165) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ea8b5af535e01bdad6a9ad7a9a37a80018000), (unpackWindows 4 3 5 0x15254940028000), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735369165) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 10280317217
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303efc3f7f032fc0f4f3f1fcfc4f0fdfc3c400f13c3c4f031000c3f030fc0c433f1
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cffc33ff0fe3c33c33cfffcf83f3e3fcfbf33e0ccf8f33e03cf8f0fe
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 11944317217
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156c83268400000032810000c40ca04ab2800379d5cee37b2b0173bd5ecac0000000006016538000180000106206000558000281
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156cabd93c0003d90617000a37b20bc002d5ec82f2ae6f642ec8000320c4032aca0000e08002800058e000b0621638055806f617
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737054119901) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ecabd90655e01bd90655ec1bd906200018000), (unpackWindows 5 3 5 0x1573015655940028000), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737054119901) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 12008317217
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28df57cd000b57d5f3400041882810000000ca040003d882812aca000de74059c2afab00166f642ac0059806fab00000000060165380001800166fabeac00558000281
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf64185c0028dec82f015601bd85c0003eaf61700010abd85c002b20c9a2000157b100c0028dec9a22aca0000e08002800058e000b57b2688000320c403
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723605453) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x642b57d46fabd90855efabc037b20cabd837b00018000), (unpackWindows 4 3 5 0x15655940028000), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723605453) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 12072317217
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x137cde7400000032812aca000de74000419379d000ec9be680003be6f9a0000000006016538000180000ec8326800558000281
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dec82f0000f9bd00c055806f6170000f64185c000320c40300010620e080004de8382000a0001638000326f403
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497154) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26f9c1937b20f9bd937806f641837b00018000), (unpackWindows 4 3 5 0x15655940028000), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497154) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 12584317217
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55ce0c9a50000c48ca04ab2800379d0156c8326940558000281000000006016538000180000106246000000003281
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c19382f0000f64185c0003270617000a37b20bc0004e0c483000a0001638002c18958e0000c83120c055806f617
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497154) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x20c9b2707b2001be706320c1bd906240018000), (unpackWindows 4 3 5 0x15655940028000), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497154) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 12648317217
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb3b8df57e52cef57d5f9400041892812aca000de74059bd90bb19df2fabeac005580002810000000060165380001809df201beac00000003281
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x166fabd97c0003d90617000a37b20bc002d5ec84f2cef57b3308000320c483000a0001638002b20c9a62cee37b3308055806f617
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497154) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afa8df57b20fabc037b20cabd837b00018000), (unpackWindows 6 3 5 0xb3b80b3015655940028000), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497154) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 14120317237
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffcc3ef3f7c320fff0f1f0c40f13330030f0c300cf330cfd
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 14120317277
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c7ccc00c3c303330c31
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffcc3ef3f7c32c0f83ff
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 14120317337
noncomputable def c1280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30c0cf03030cf3c3ff000c3c30fcc000c
noncomputable def c1280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c7fcc3333ccc3f33c31
noncomputable def c1280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1280tll c1280tlr
noncomputable def c1280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbf32f3cbff23ff7ffdfcf4cfdf3f7c32
noncomputable def c1280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffffe3cfbf3ef3f8cff
noncomputable def c1280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1280trl c1280trr
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1280t⟩
theorem c1280tll_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tll.values = true := by
  decide +kernel
theorem c1280tlr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tlr.values = true := by
  decide +kernel
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1280tll c1280tlr (by decide +kernel) c1280tll_closed c1280tlr_closed
theorem c1280trl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280trl.values = true := by
  decide +kernel
theorem c1280trr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280trr.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1280trl c1280trr (by decide +kernel) c1280trl_closed c1280trr_closed
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 14120317377
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4cf1f3c7ccc00c3c303333c31
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcf83ff3ffc33ef0c8c3ef0f8f3e
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 14120317437
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fbcfdf0c83ff03c7cfcf0c7c3c00c3c3033f0cfd
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 14120317457
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f7c3230fbcff
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 14120317477
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fbc3230f83ff33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 14120317497
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffc3230f83ff33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 14120317537
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f03f000c3c30f0f03fc
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3e33fbffd33f7cfdf0c8ffe
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 14120317577
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcffe30f83fefffbcfd03c4cfdf3f0030f0c0cfcf0c7c32
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 14120317597
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffcc3ef3f7c320fffc3103c4cfc00c3c30f3f0cfd
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 15400317217
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3230f83ff03c4cfd00c3c30f0c7cfd
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 16680317217
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f40f100c3c30f0c7c3d
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 18024317217
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f7c3100c3030f0c00f1
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30fbc3ef00ccff
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 18088317217
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7c3100c3c30c0c40f1
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30fbc03f0ffcff
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 18152317217
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfef0c8c3ef3f70fd33f703230f40f1c3c7c3000c0c30f0c40fd
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0fffc330ff3c3f00c3c33f0c0ff
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 18408317217
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f4cfdf3f40f100c3c30f0c4c3d
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff00cc3ff0fccff
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 18472317217
noncomputable def c1295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff00fc3ff3fcc3ef3f7c3203c4030f0c3c3133f7c3e
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1295t⟩
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  decide +kernel
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 18664317217
noncomputable def c1296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1296t⟩
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  decide +kernel
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 18728317217
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 18792317217
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 19048317217
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 19112317217
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 20520317237
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fcc0ff30c3ccf0f300fcc0033300cc000c3f0300003003cc
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffff0320c0f833ffc03c4f0fdfff30f031003c7f0fd
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3c3f0cc00), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 20520317337
noncomputable def c1302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c33ff00030c0cfcc3cf000c3c300cc03f0
noncomputable def c1302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1ffc7f3103c7cf13f33fccfc33ccc0f33c31
noncomputable def c1302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1302tll c1302tlr
noncomputable def c1302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbf32f3cbff23ff7ffdfcf4cfdf3f7c32
noncomputable def c1302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffefcf8cfef3f8cff
noncomputable def c1302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1302trl c1302trr
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1302t⟩
theorem c1302tll_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tll.values = true := by
  decide +kernel
theorem c1302tlr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tlr.values = true := by
  decide +kernel
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1302tll c1302tlr (by decide +kernel) c1302tll_closed c1302tlr_closed
theorem c1302trl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302trl.values = true := by
  decide +kernel
theorem c1302trr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302trr.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1302trl c1302trr (by decide +kernel) c1302trl_closed c1302trr_closed
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 20520317377
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32be80039cd7afa000e75400000032812a4a000ea7400c8e7b5b1001e39ed8b000c8e7b62c000000006012538000180000a3ac6c900548000281
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x65601cf7dc1958073eee015201d625c0f58073df700013db32f80f58075ec62a4a0000e08002800048e000158d9e580004f6cce6
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2028672473) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x73d807500e63ac40018000), (unpackWindows 8 3 5 0x32003c19581eb015254940028000), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2028672473) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 20520317437
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f03f000c3c30f0f03fc
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3e33fbffd33f7cfdf0c8ffe
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 20520317457
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c3103c43f10ff0ffc00c3c300fc3ffc
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30f8cfe3ff7ffdf0c8ffe
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 20520317477
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd03c43f1f0f4ffcfff03f000c3c300ff3c31
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3f8ffef0c8c3e33fbffe
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 20520317497
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c3103c43f10ff0ffc00c3c300fc3ffc
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33f8ffefff7c3230f8cff
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 20520317537
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c3103c43f10ff0ffc00c3c300fc3ffc
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33f8ffefff7c3230f8cff
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 20520317577
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f43f1f0c40f1f0f43fc3ff03f000c3c3033f3ffc
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0ffccfe0ff83f2fff7c3230f8ffe
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 21928317217
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd03c43f100c3c30f0c7c3d
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ff83c3f0c8c3e33f8cff
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 21992317217
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff43f130f7c3100c3c3003c7c3d
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffe0f0ccfe30f80fe0ff80ff
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 22056317217
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd03c43f100c3c30f0c7c3d
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0c0ff30f8cfe3ff8cff
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 22184317217
noncomputable def c1313tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff1033c4f3f103fc4f031000c3f03003cc000f1
noncomputable def c1313tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff40ffd0fff4f3fd3c3f7f0fd0cff7f3fd
noncomputable def c1313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1313tll c1313tlr
noncomputable def c1313trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc3fcff83ffeffffbf0fefc0c8303e0fcf833fe
noncomputable def c1313trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3fffc3fc33ff3cffc0fff
noncomputable def c1313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c1313trl c1313trr
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1313t⟩
theorem c1313tll_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tll.values = true := by
  decide +kernel
theorem c1313tlr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tlr.values = true := by
  decide +kernel
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1313tll c1313tlr (by decide +kernel) c1313tll_closed c1313tlr_closed
theorem c1313trl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313trl.values = true := by
  decide +kernel
theorem c1313trr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313trr.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c1313trl c1313trr (by decide +kernel) c1313trl_closed c1313trr_closed
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 22312317217
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffdf0f4cfdf3f7c3103c4cf000c3c303fc03f1
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33f8ffef0c833230f83c3
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 22376317217
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c8e6f8d50000f8dda54ab2800399d000a39beab4000000328100000000601653800018001560000a040003eaf281
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cdf1be700011bb500c0558073797000137d5e5c0003508403000a0001638002cdf5cbe0000842100c0005da8403
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497154) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf8de6fa80739be239be376dda86a1084200018000), (unpackWindows 4 3 5 0x15655940028000), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497154) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 22568317217
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c3c30f0c7c3d
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ff83f3f0c8c3e33f8cff
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 22632317217
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c3c30f0c7c3d
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ff83f3f0c8c3e33f8cff
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 22696317217
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c3c30f0c7c3d
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ff83f3f0c8c3e33f8cff
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 22824317217
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfdf0c40f100c3c300fc03f1
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ff83f3f0c8c3e33f8cff
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 22888317217
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c3c30f0c7c3d
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ff83f3f0c8c3e33f8cff
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 23016317217
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c3c30f0c7c3d
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ff83f3f0c8c3e33f8cff
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 23080317237
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40f1c3c7fcccf30fccf0c7cccc330cccc030030f0c000c03303cc
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffffecff8ffe0ffcc3e3fcbff20fc8ffdfff7c32cfc83fe
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 23080317277
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8ffdfff4cfdc3c4c3df3f7c31ff30c31f330030f0c0ccc3f300f1
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff0fffff80ff0fff3fec3f83fec0fb3f23fcbff230f8ffe
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 23080317337
noncomputable def c1324tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc30c0cf03030cf3c3ff000c3c30fcc000c
noncomputable def c1324tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3df0c7f31f330fccff300f1
noncomputable def c1324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1324tll c1324tlr
noncomputable def c1324trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f2ffc8c3ef0cbf32f3f4ffdfff7cf2
noncomputable def c1324trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffefcfbcfe0ff8cff
noncomputable def c1324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1324trl c1324trr
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1324t⟩
theorem c1324tll_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tll.values = true := by
  decide +kernel
theorem c1324tlr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tlr.values = true := by
  decide +kernel
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1324tll c1324tlr (by decide +kernel) c1324tll_closed c1324tlr_closed
theorem c1324trl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324trl.values = true := by
  decide +kernel
theorem c1324trr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324trr.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1324trl c1324trr (by decide +kernel) c1324trl_closed c1324trr_closed
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 23080317377
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff4cfd3fc7c3df3f7c3103c4ccc00c3c303f30cf1
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0fffcfe0ffbc3e0fc8c3e0cf8ffe
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 23080317397
noncomputable def c1326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff30ccc3c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c1326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffdf0cbcfdfcf4cfd3ff4c3df0f7cf1fcc40f1ffc4f3d
noncomputable def c1326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1326tll c1326tlr
noncomputable def c1326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe3ff8cfefcf80fef3f8c3ef0f83f203cbcf2ffc8f3e
noncomputable def c1326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcffc3f00fcc3f0cfc0ff
noncomputable def c1326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1326trl c1326trr
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1326t⟩
theorem c1326tll_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tll.values = true := by
  decide +kernel
theorem c1326tlr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tlr.values = true := by
  decide +kernel
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1326tll c1326tlr (by decide +kernel) c1326tll_closed c1326tlr_closed
theorem c1326trl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326trl.values = true := by
  decide +kernel
theorem c1326trr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326trr.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1326trl c1326trr (by decide +kernel) c1326trl_closed c1326trr_closed
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 23080317437
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffcf0c40f133f3cfc00c3c30f0f0ffc
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff30f83fefff7c320fc8ffe
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 23080317457
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7c3d33f7cfd3ff3c3100c3c3033f00f1
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffe0fc8c3e0ff8cff
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 23080317477
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c3233f7cfd3ff7c3103c4cfc00c3c303ff3c3d
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0ff8ffe30fbc3ef3fbffe
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 23080317497
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c3233f7cfd3ff7c3103c4cfc00c3c303ff3c3d
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffefffbcfe30f8cfe0ffbc3f
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 23080317537
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd3ff7c3d03c43f133f43fc3ff03f000c3c3033f3c31
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ff8c3ef0c83f233fbffe
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 23080317577
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c4cfdf3f4ffc00c3c3033f3c31
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fef0c83f230f8ffe
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 23080317597
noncomputable def c1333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c4cfdf3f4ffc00c3c3033f3c31
noncomputable def c1333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fef0c83f230f8ffe
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1333t⟩
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  decide +kernel
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 24552317217
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f40f100c3c30f0c4c3d
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3c330f80fe0ff80ff
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 24744317217
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff7f032fc3f7f03d3c3f7f3fd3cfc400f1033c40f30000c3f0303c0c4fff1
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fc0fc33c3fff3fe0fcfbf0feffff833ff
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 24872317217
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3ef0c83320f0fcfd03c4cfd3fc0030f0c0cf0f0c43fd
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 25192317217
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfdfff40f100c3c30f0c7c3d
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33f8ffe0fcfcff
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 25384317217
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7c3d33f7cfdf0c40f100c3c300fc03f1
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f330f8cfe3ff8cff
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 25448317217
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f40f100c3c30f0c43f1
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f330f8cfe3ff8cff
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 424693297
noncomputable def c1340tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33f3303c033f00c00cc03330000c0f030fc0c0f330
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf13c3c7f0f1033c7f0313cc33f30c3c0c400f1
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1340tll c1340tlr
noncomputable def c1340trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fbfccdfc0c8303e033343ccd0c334f0cdfc334fccd
noncomputable def c1340trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc3f030c0cc33330c00c3fccfbc003fc00cc0c3
noncomputable def c1340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1340trl c1340trr
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1340t⟩
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tll.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlr.values = true := by
  decide +kernel
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340trl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trl.values = true := by
  decide +kernel
theorem c1340trr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trr.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1340trl c1340trr (by decide +kernel) c1340trl_closed c1340trr_closed
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 424709297
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c430cd003c430f13c3c7f00c3c0c7f030000c0f0303c033f031
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c003fc00c333e3ccfbf33e3c0fbf03efc337f0320c0f8033e
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 424781297
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f10fc7c3d3033c0c00c0c30f0c3c31
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00ccfe3ffb003fff7c32f3f43fd3ff4c3e
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 424789297
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd3c0c400f10c3f4f00c000c0f030fc0c3f00c
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00ff3fef000c33fefc0c8303e00ff8f3fe
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 424645337
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c7c3230fbc0c00c000c3033c31
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 424693357
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc0330c8c0df037c3203c4031f0c4c0c00c000cf03000d
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 424773357
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1268ca04002be4f92c01560000a0400000032812aca0022070002a20d92c00000000600000364d1800000f934600002b64f92c
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16538000403000a0001638002b64d58e000af935638055c9f27b5000106c9a5400049f2695015706c9ed4ab28000382
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22952347285) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24f941b20220f93db27be4d6c9a88340040000), (unpackWindows 4 3 5 0x15655940028000), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22952347285) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 424781357
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f403d30f7c3df0c40f100c0c0cf0303f1
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330f8cfe3ffbffdf3f43fd3ff7c32
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 424789357
noncomputable def c1348t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0033c3fbf0fe003fbf0320c0f830fe3c0f400f10c0f7f00c000c0f00c3c0c7f03d
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1348t⟩
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348t.values = true := by
  decide +kernel
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 1704645397
noncomputable def c1349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0fbc3230fbc0333c7c3103c4c0c00c3030f033cf1
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1349t⟩
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  decide +kernel
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 2984645397
noncomputable def c1350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f00f303fc03f0c8c3e003f0f1f0c40f100c40303033c0cc0c4c32
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1350t⟩
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  decide +kernel
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 4264645397
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32300cbf00c3c0c400f1f0030300c000c0000c30030f00c
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00ffc03ff0030003c300f0c00f3003fc0c8303e0000cf003
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 8104645397
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0330f8003003fc3103c4c0c00c000cf033c32
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 10664645397
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c40f100cbc0c00c000c3030c31
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0330fbc3e000fc03
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 11944645397
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f000fc03003c0f1f0cbc0c00c0c0cf0c4c3e
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 15784645397
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc0300ffc3103c7c0c00c0c0c30c7c32
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 17064645397
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc0300fc0f130cbc0c00c0c0cf0c7c32
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 18344645397
noncomputable def c1357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff00c003300c03ff0cbc3103c4c0c00c000cf030c3e
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1357t⟩
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  decide +kernel
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 424693437
noncomputable def c1358tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f0fcfc03ff03c3c3f0f0000c3f03003cc033f0
noncomputable def c1358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c43f3c3fcf3ff3c3ccf3f33c3c0f3f03c0ccf00f3c
noncomputable def c1358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1358tll c1358tlr
noncomputable def c1358trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3433cd3cf37f3cdfc034f0cd033c4f3f13ffc7f0cd
noncomputable def c1358trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f003fc3fbf3feffff8303e3ff37ffcdfc0c83f3e
noncomputable def c1358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1358trl c1358trr
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1358t⟩
theorem c1358tll_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tll.values = true := by
  decide +kernel
theorem c1358tlr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlr.values = true := by
  decide +kernel
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1358tll c1358tlr (by decide +kernel) c1358tll_closed c1358tlr_closed
theorem c1358trl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trl.values = true := by
  decide +kernel
theorem c1358trr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trr.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1358trl c1358trr (by decide +kernel) c1358trl_closed c1358trr_closed
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
