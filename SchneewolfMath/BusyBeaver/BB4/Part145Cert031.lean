import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2596M : Machine 4 := unpackMachine4 734868477
noncomputable def c2596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f433fdcc0c400f10c3f43ff03ffc033f0000c0f0303cfc0300c
noncomputable def c2596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33cfccc0fce33f380f3303fc803ce0fff73ffd300c8c3ce
noncomputable def c2596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2596tl c2596tr
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2596t⟩
theorem c2596tl_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596tl.values = true := by
  decide +kernel
theorem c2596tr_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596tr.values = true := by
  decide +kernel
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2596tl c2596tr (by decide +kernel) c2596tl_closed c2596tr_closed
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 1054868477
noncomputable def c2597tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x49632812a0e000de54a8380002810000f82d8500004a4b6140000000ca04002800040c000b092d030000424b1800000000060107280001800001292c600002ca4b40c
noncomputable def c2597tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf8496cc0004a525b3000a37c168c002c2525a3000b294968c006425292e0151294a4b80543e1292e015001be0780060df092e0151094a4b80064a5292e
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a5284a4f8486f8006f9497092c0018000), (unpackWindows 4 3 5 0x150541c0028000), c2597t⟩
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597tl.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597tr.values = true := by
  decide +kernel
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 2) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 1118868477
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x464d795000ef9362f400046492812a8e000de540003e4d795000ad8cac90aa38000281000000006014728000180000a00014300000003281
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28df26ab000ad8c9b6c05b49b1aca016d26c65580003632483000126bce08055006f91e2daaf936314b6ac64d8c501540000e0800049b191e
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013242045) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6c6437ca4d8806f8c9af9340018000), (unpackWindows 5 3 5 0xb60154551c0028000), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013242045) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 1182868477
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c83f3d0c3f730fdcc0c400f1000c0f0300c030333d
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccf333303ccc3f3330f38033303338ccce00f383333
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 1326868477
noncomputable def c2600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe333f03233f40320ff8c3103c700c00c3c3030330f1
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2600t⟩
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  decide +kernel
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 2606868477
noncomputable def c2601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303233f7cfd03f703df0f70fd03c703130c7c3000c0c3030330f1
noncomputable def c2601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffffb3fe3ffbc0ff3fbff233fb3f2f3c83f23fc83fe
noncomputable def c2601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2601tl c2601tr
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2601t⟩
theorem c2601tl_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tl.values = true := by
  decide +kernel
theorem c2601tr_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tr.values = true := by
  decide +kernel
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2601tl c2601tr (by decide +kernel) c2601tl_closed c2601tr_closed
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 7726868477
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c730c30c40f1c030c0c00c3c30003030c
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3fecff8c0f03c80fe33f4032c0cb0fe
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 14126868477
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33ff3fec0c83fe3ff8cfd03c70f1f030030f0c0c0c30c7cfd
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 15406868477
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfd30c7c3100c3c3030300f1
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffffbc3f33ff3fe33fbcfe0ff8ffe
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 126868477
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c43cccf30c3130300cc00c3c3000330cc
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c0c3c30c3c303f83fe00cb03200fb3fe
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 254868477
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30ff80fec3fb3fe33f40f1c3c4c0c00c3c3030c7032
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 446868477
noncomputable def c2607tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a0e0000a040003e2a614000138a9850002800040c000000006010728000180000138a8600002ce2a40c
noncomputable def c2607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2b39ce714a8abe739c5032af9ce714a8a8df39c50001150ca04a838003795032a01be7140ca8df39c5
noncomputable def c2607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2607tll c2607tlr
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x139c54cc002ce715230000f9c54cc0064e738d60018f9ce3580544e738d6000a37c548c0060df38d6015139c6aa80064e71aaa0150f9c6aa80540000382015001be2780060df1aaa0018f9c6aa80543e738d6
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54440442309) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2739be731be739c5f388df100df38a80018000), (unpackWindows 5 3 5 0xc0150541c0028000), c2607t⟩
theorem c2607tll_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tll.values = true := by
  decide +kernel
theorem c2607tlr_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tlr.values = true := by
  decide +kernel
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2607tll c2607tlr (by decide +kernel) c2607tll_closed c2607tlr_closed
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54440442309) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 510868477
noncomputable def c2608tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e6c795000119d5e540000003281000119a0a04aa38003795000ac8cea80002d633aa0000000006014728000180000a0001430aa38000281
noncomputable def c2608tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa37cd8ac0004eb199e0000c8cd00c000563340300013abce08055006f99e000f19d62f405500003820001363ce080004d9199e
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1004980413) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x233ad633646637ce758cd9100def9b00018000), (unpackWindows 4 3 5 0x154551c0028000), c2608t⟩
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608tl.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608tr.values = true := by
  decide +kernel
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1004980413) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 766868477
noncomputable def c2609tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00f8c032f00c830fdcc0c400f1cc3f4f3ccfc33033ccfc03000303c0c0300c3c333f3cc
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff303fccf3f3fcfcc3ff30cfccf0f3fc3ccc3fef03f803fef0ffb33f3
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2609t⟩
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609tl.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 1086868477
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4d632812a0e000de54a8380002810000f8ad8500004e6b6140000000ca04002800040c000b19ad030000466b180000000006010728000180000139ac600002ce6b40c
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf8cd6cc0004e735b3000a37c568c002c6735a3000b39cd68c00646739ae015139ce6b80543e339ae015001be2780060df19ae015119ce6b80064e739ae
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4e738ce6f8cc6f8806f9cd719ac0018000), (unpackWindows 4 3 5 0x150541c0028000), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 1150868477
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x46ad795000ef9b62f400046692812a8e000de540003e6d795000ad8cec90aa38000281000000006014728000180000a00014300000003281
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28df36ab000ad8d5b6c05b4db1ace016d56c6b380003633483015401be6780004db199e01540000e080004daf382000156bce0800055b199e
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013635261) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b1ab6331be756c66d8806f8d5af9b40018000), (unpackWindows 4 3 5 0x154551c0028000), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013635261) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 1214868477
noncomputable def c2612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffd0c3f730fd0cff73031000c0f0300c03000f1
noncomputable def c2612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcc0ff30ffcc0ffe03fc803fe30ff8cffe
noncomputable def c2612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2612tl c2612tr
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2612t⟩
theorem c2612tl_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612tl.values = true := by
  decide +kernel
theorem c2612tr_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612tr.values = true := by
  decide +kernel
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2612tl c2612tr (by decide +kernel) c2612tl_closed c2612tr_closed
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 1285276477
noncomputable def c2613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf33f70320038c3103c4c0c00c3c3003330f1
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2613t⟩
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  decide +kernel
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 1291676477
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f03233f40320038c3103c4c0c00c3c3003330f1
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 1301276477
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c70cc30c40f13033c0c00c3030f0c00cc
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f032f3c4cfdf3f400e
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 1307676477
noncomputable def c2616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f03233f40320038c3103c4c0c00c3c3003330f1
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2616t⟩
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  decide +kernel
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 1320476477
noncomputable def c2617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf33f703200f8c3103c4c0c00c3c3003330f1
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2617t⟩
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  decide +kernel
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 1323676477
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c40cc00c3c3030330cc
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3c03ef3f703230c83cf
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 1336476477
noncomputable def c2619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf33f703200f8c3103c4c0c00c3c3003330f1
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2619t⟩
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  decide +kernel
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 1339676477
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c40f1c3c4c0c00c3c3000300cc
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f0f200cb03203c803e
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 2818076477
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c403d303003100c0c30f0c0c31
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c00f033f0cf0f0f3c3c0c80c3c30cfc3
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 2946076477
noncomputable def c2622tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30cf0cf3c300f0cffcc0300cc3c333f30f3cc03f30c3cc000303c0c00f3033cc0ff30
noncomputable def c2622tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fdff3c400fdcf3c7ccf10f3c4fcf1c33c700f1033c730313fc33ff0c003c4ccf1
noncomputable def c2622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c2622tll c2622tlr
noncomputable def c2622trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fc8c0323f3f7fcfd00fc83cfd333f7ccfd033f7c0fd0c3f730fdc33f73cfd
noncomputable def c2622trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff0f3f03cf30f3c33cffcf0f33c33cf0fc3c3c0f0cc3c30cf0c03cf
noncomputable def c2622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c2622trl c2622trr
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2622t⟩
theorem c2622tll_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tll.values = true := by
  decide +kernel
theorem c2622tlr_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tlr.values = true := by
  decide +kernel
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c2622tll c2622tlr (by decide +kernel) c2622tll_closed c2622tlr_closed
theorem c2622trl_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622trl.values = true := by
  decide +kernel
theorem c2622trr_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622trr.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c2622trl c2622trr (by decide +kernel) c2622trl_closed c2622trr_closed
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 3138076477
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2039ddf94aa38003795002039eb2c4aaa00039bd043201cefa0aa38000281000000006014728000180000a00014300000003281
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550073d53015401be87c0028e7a62b00013bbf50c0005dfa4030000842100c00069084030000fd2100c0004f4c817
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x73d5dfa1cee01ce777bf48d21084200018000), (unpackWindows 5 3 5 0x100154551c0028000), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 3458076477
noncomputable def c2624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fdc3c703dc3f703130c7c3000c0c3030300f1
noncomputable def c2624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2624t⟩
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tl.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tr.values = true := by
  decide +kernel
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 3845276477
noncomputable def c2625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f03233f40320338c3103c400c00c3c3030330f1
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2625t⟩
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  decide +kernel
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 3851676477
noncomputable def c2626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00e00cb03203380f1c3c4c0c00c3c3030c4cfd
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2626t⟩
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  decide +kernel
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 3854876477
noncomputable def c2627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0ce00cb032003c0f1c3c4c0c00c3c3030c4cfd
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2627t⟩
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  decide +kernel
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 3861276477
noncomputable def c2628tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00c30cc3c3300c030f030000c0c030f00c00330
noncomputable def c2628tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f10c3c730f13c3c730310cc30f30cfcc3000f1
noncomputable def c2628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c2628tll c2628tlr
noncomputable def c2628trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0320c3f730fd300cbfcf10f3c73cf13f3c7303d
noncomputable def c2628trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cff033c03cf30f3f00cef03cb000e00338c0cf
noncomputable def c2628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2628trl c2628trr
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2628t⟩
theorem c2628tll_closed : every (GhostNGram.checkLocal c2628M c2628S 2) c2628tll.values = true := by
  decide +kernel
theorem c2628tlr_closed : every (GhostNGram.checkLocal c2628M c2628S 2) c2628tlr.values = true := by
  decide +kernel
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 2) c2628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c2628tll c2628tlr (by decide +kernel) c2628tll_closed c2628tlr_closed
theorem c2628trl_closed : every (GhostNGram.checkLocal c2628M c2628S 2) c2628trl.values = true := by
  decide +kernel
theorem c2628trr_closed : every (GhostNGram.checkLocal c2628M c2628S 2) c2628trr.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 2) c2628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2628trl c2628trr (by decide +kernel) c2628trl_closed c2628trr_closed
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 2) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 3867676477
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f133c7cf1f030c3100c3c3030300f1
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcffcc80ce0ccb3323ccb0ce
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 3877276477
noncomputable def c2630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3ccfdc0c80fe30c40f100c3c3030330f1
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2630t⟩
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  decide +kernel
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 3880476477
noncomputable def c2631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cf03fb03200f80cf30f40f1c3c4c0c00c3c3030c4cfd
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2631t⟩
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  decide +kernel
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 3883676477
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c303033c31
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fef0c8c3e03f83cf
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 3886876477
noncomputable def c2633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc0c80fe303c0f1c3c4c0c00c3c3030c4cfd
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2633t⟩
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  decide +kernel
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 3896476477
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f103c70f133c4cccf330c0c00c3c30f030c31
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc3f83cfcf3f032c0f8cfd3fc7ff1f3f40fe
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 3899676477
noncomputable def c2635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f3f2c0c83f203f80f1c3c4c0c00c3c3030c4cfd
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2635t⟩
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  decide +kernel
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 5186076477
noncomputable def c2636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00fc0c8003033c0f1c3c4c0c00c3c3030c4cfd
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2636t⟩
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  decide +kernel
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 5250076477
noncomputable def c2637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fd303003100c0c30f0c0c31
noncomputable def c2637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf003c0cf0f3f3c3c0c80030f0cfc3
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2637t⟩
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tl.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tr.values = true := by
  decide +kernel
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 5314076477
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003f032000c0cf33f40f1c3c4c0c00c3c3030c4032
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 5506076477
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13033c0c00c3030f0c0c31
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cff3f7032000f0cf
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 5634076477
noncomputable def c2640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003f032000c0cf33f40f1c3c4c0c00c3c3030c4032
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2640t⟩
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  decide +kernel
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 5890076477
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00fc0c8033033c0f1c3c4c0c00c3c3030c4cfd
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 5954076477
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c303033c31
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30c8033003f0cf
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 6210076477
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00fc0c8033033c0f1c3c4c0c00c3c3030c4cfd
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 6274076477
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70f130f4c3100c3c3030300f1
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3c00f03cb0f200cc0cf
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 7810076477
noncomputable def c2645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f4c0fdcc0c400f1033c73f300c0300f30000c0f0300fcc03f0c
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf30f3c03c30cf0f33c3cf3f4c032cc3f40cfd333f4c3f2
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2645t⟩
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tl.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 7938076477
noncomputable def c2646tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc00f300fcc03330000c0f03000cc33330
noncomputable def c2646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcf7303dcccf400f10cc303f0ccc0c40cf1
noncomputable def c2646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2646tll c2646tlr
noncomputable def c2646trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc8c0f2333cb3cfdcc3f40cfd333f4c032
noncomputable def c2646trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3ccccf00f3cc0cf0cf0f33c30033c0ccf
noncomputable def c2646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c2646trl c2646trr
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2646t⟩
theorem c2646tll_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tll.values = true := by
  decide +kernel
theorem c2646tlr_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tlr.values = true := by
  decide +kernel
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2646tll c2646tlr (by decide +kernel) c2646tll_closed c2646tlr_closed
theorem c2646trl_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646trl.values = true := by
  decide +kernel
theorem c2646trr_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646trr.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c2646trl c2646trr (by decide +kernel) c2646trl_closed c2646trr_closed
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 8066076477
noncomputable def c2647tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0cc3c30cf0c0c030ff30ffcc00f0c0fcc0cf30f3cc00f30000c0f030c3cc33f30
noncomputable def c2647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3c7fcf10f3c4ccf1f33c73cf1033c400f1c03c7ff0ccfc30ff0ccc0c70cf1
noncomputable def c2647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c2647tll c2647tlr
noncomputable def c2647trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c330fcbc3f200fcbfcfd300cb03f2cf3f7ccfd0f3f70cfdcc3f40cfd333f4fcfd
noncomputable def c2647trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cf0cf3cc3cff0f3f33cf00f3cf3c3fcf0c33c330f0fc3c3ccf0f03cf
noncomputable def c2647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197571) c2647trl c2647trr
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2647t⟩
theorem c2647tll_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647tll.values = true := by
  decide +kernel
theorem c2647tlr_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647tlr.values = true := by
  decide +kernel
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c2647tll c2647tlr (by decide +kernel) c2647tll_closed c2647tlr_closed
theorem c2647trl_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647trl.values = true := by
  decide +kernel
theorem c2647trr_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647trr.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197571) c2647trl c2647trr (by decide +kernel) c2647trl_closed c2647trr_closed
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 2) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 8130076477
noncomputable def c2648tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c0cc3033f00c3c03cf00ffc00f300fcc03330000c0f030cccc33f30
noncomputable def c2648tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cf73f3d30cf7333d03cf40cf1cc0f40f31cc0c40331003c4033d
noncomputable def c2648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c2648tll c2648tlr
noncomputable def c2648trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c8c3f2cfff4c032303c803fdccff4ccfdcc3f40cfdcf3f40ffd
noncomputable def c2648trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf3033ccccf00f3c33c3ccf0f3cc30330c3cc300f0c0fc3
noncomputable def c2648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c2648trl c2648trr
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2648t⟩
theorem c2648tll_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tll.values = true := by
  decide +kernel
theorem c2648tlr_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tlr.values = true := by
  decide +kernel
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c2648tll c2648tlr (by decide +kernel) c2648tll_closed c2648tlr_closed
theorem c2648trl_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648trl.values = true := by
  decide +kernel
theorem c2648trr_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648trr.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c2648trl c2648trr (by decide +kernel) c2648trl_closed c2648trr_closed
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 8258076477
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x106bd00c055006f81f0000f42100c05500003820000842100c00035e84032a8e000de54aa380002810000000ca04002800050c000000006014728000180000a37c1aa00003e0d795
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xdf0835e01bdf06b5e87a1084200018000), (unpackWindows 4 3 5 0x154551c0028000), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 8450076477
noncomputable def c2650tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0cc3c30cf0c0c030ff30ffcc00f0c0fcc0cf30f3cc00f30000c0f030c3cc33f30
noncomputable def c2650tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd3f3c7fcf10f3c4ccf1f33c73cf1033c400f1c03c7ff0ccfc30ff0ccc0c70cf1
noncomputable def c2650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c2650tll c2650tlr
noncomputable def c2650trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f2c0fc8c3f2300c8fcfdff3f403f20f3f4ccfdf33f40cfd3c3f7f0fdc33f73cfd
noncomputable def c2650trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff0f3f03cf30f3c33cffcfcf33f33cfcfc3f3c0fccc3f30cfcc03cf
noncomputable def c2650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2650trl c2650trr
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2650t⟩
theorem c2650tll_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tll.values = true := by
  decide +kernel
theorem c2650tlr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tlr.values = true := by
  decide +kernel
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c2650tll c2650tlr (by decide +kernel) c2650tll_closed c2650tlr_closed
theorem c2650trl_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trl.values = true := by
  decide +kernel
theorem c2650trr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650trr.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2650trl c2650trr (by decide +kernel) c2650trl_closed c2650trr_closed
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 2) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 8578076477
noncomputable def c2651tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c0cc303f30cfcc0300c0ccc33330000c0f03000cc00f30
noncomputable def c2651tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3d0c3f4333dcccf43f3d033c4303d0fc333031003c7303d
noncomputable def c2651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c2651tll c2651tlr
noncomputable def c2651trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfcc0cf2333c8c3f2300c800f2033f4ccfdcf3f4c0f2
noncomputable def c2651trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c3ccf3f33c03cf3c33c0ccf0033cc0cf0c33ccccf
noncomputable def c2651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c2651trl c2651trr
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2651t⟩
theorem c2651tll_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tll.values = true := by
  decide +kernel
theorem c2651tlr_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tlr.values = true := by
  decide +kernel
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c2651tll c2651tlr (by decide +kernel) c2651tll_closed c2651tlr_closed
theorem c2651trl_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651trl.values = true := by
  decide +kernel
theorem c2651trr_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651trr.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c2651trl c2651trr (by decide +kernel) c2651trl_closed c2651trr_closed
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 8834076477
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x56432812a8e000de54002be326a82a8e0000a040000003281000a0001430002beb250c0000000060147280001800000fac86000028df26a8
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x154d7c657c00049af483015401be47c00035f591f01540000e0800035e938200011935e54003c9afaa52aaf26be35405535f5bca
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65329045) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd7d5f593e321be4d7c64d7806f8c9af9340018000), (unpackWindows 4 3 5 0x154551c0028000), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65329045) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 8898076477
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f4ccfd0c3f400f1033c730fd0fc333f300c0300f30000c0f0300fcc33031
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf33f3c03cfccfcc0ff330f3ccff200fccc032ccff73ffd30fc833f3
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 9346076477
noncomputable def c2654tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc400f103cc43f0ccc0c43f313ffc0f3f00ffc00f30000c0f0300cfc0300c
noncomputable def c2654tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf00f3ccff203f0cc3cf300c83ffdcfff733fd0c3f730fd03ff4c3f2
noncomputable def c2654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2654tl c2654tr
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2654t⟩
theorem c2654tl_closed : every (GhostNGram.checkLocal c2654M c2654S 2) c2654tl.values = true := by
  decide +kernel
theorem c2654tr_closed : every (GhostNGram.checkLocal c2654M c2654S 2) c2654tr.values = true := by
  decide +kernel
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 2) c2654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2654tl c2654tr (by decide +kernel) c2654tl_closed c2654tr_closed
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 10114076477
noncomputable def c2655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc400f1cc0c40f310fcc43ff03ffc033f0000c0f0303cfc0300c
noncomputable def c2655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcf03fcc03cf30f3f3ffd300c80ffdcc3f433fd0fff40ff2
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2655t⟩
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tl.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tr.values = true := by
  decide +kernel
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 10245276477
noncomputable def c2656tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc333000c3033c0cc3c03f000c3c3003c33f0
noncomputable def c2656tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4cf1f3c43f130c40f10f30fccff330f1
noncomputable def c2656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2656tll c2656tlr
noncomputable def c2656trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e0c38f32fcc800ec0c833233f7cfd00cb332
noncomputable def c2656trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc3383ce3c3bf0e033b3ce
noncomputable def c2656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2656trl c2656trr
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2656t⟩
theorem c2656tll_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tll.values = true := by
  decide +kernel
theorem c2656tlr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tlr.values = true := by
  decide +kernel
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2656tll c2656tlr (by decide +kernel) c2656tll_closed c2656tlr_closed
theorem c2656trl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656trl.values = true := by
  decide +kernel
theorem c2656trr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656trr.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2656trl c2656trr (by decide +kernel) c2656trl_closed c2656trr_closed
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 10251676477
noncomputable def c2657tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f1f033ccc00c3c303033fcc
noncomputable def c2657tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8032c0c833233f7cfd3fc7ff130f4ffd
noncomputable def c2657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2657tll c2657tlr
noncomputable def c2657trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3b00e0c3b30e0fcb3f2fcc80f2c3c800e
noncomputable def c2657trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcf380cf033b0ce0f3b0cf
noncomputable def c2657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2657trl c2657trr
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2657t⟩
theorem c2657tll_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tll.values = true := by
  decide +kernel
theorem c2657tlr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tlr.values = true := by
  decide +kernel
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2657tll c2657tlr (by decide +kernel) c2657tll_closed c2657tlr_closed
theorem c2657trl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657trl.values = true := by
  decide +kernel
theorem c2657trr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657trr.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2657trl c2657trr (by decide +kernel) c2657trl_closed c2657trr_closed
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 10261276477
noncomputable def c2658tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4676a536910afd814da4446760536910afda94da44000a0001030002c6d240c00000000601072800018000011b48600afd8003a44
noncomputable def c2658tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x578071dd90000000ca040005a432812a0e000e25519da94a6d02bf60529b4119d814a6d02bf6a529b40a838000281
noncomputable def c2658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 755243198160) c2658tll c2658tlr
noncomputable def c2658trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b6367a27ee800014380003636916000a38d9e88a8ca94d8ed2a32a6c7764057814d8ed015ea5363b40540000382
noncomputable def c2658trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5429b1b670150d8db3280540071b1f000aa6c6cfdfba294a536cee800294d9fba014a536cee805294db3ba294a536
noncomputable def c2658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2180232815926) c2658trl c2658trr
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23531822553) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8da36929b100e2a5340a6a94a029400280018000), (unpackWindows 8 3 5 0x467657eca8c80af0150541c0028000), c2658t⟩
theorem c2658tll_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tll.values = true := by
  decide +kernel
theorem c2658tlr_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tlr.values = true := by
  decide +kernel
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 755243198160) c2658tll c2658tlr (by decide +kernel) c2658tll_closed c2658tlr_closed
theorem c2658trl_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658trl.values = true := by
  decide +kernel
theorem c2658trr_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658trr.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2180232815926) c2658trl c2658trr (by decide +kernel) c2658trl_closed c2658trr_closed
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23531822553) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 10267676477
noncomputable def c2659tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc31f0c7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c2659tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffd30f4f3d33f7cf13fc70f1fcc40f133c7ff1
noncomputable def c2659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2659tll c2659tlr
noncomputable def c2659trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e303b3f2fccb0f20038332ccc8c3200cb032f0c8f32
noncomputable def c2659trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3f0cecf38f0e0c3b30efc380cf
noncomputable def c2659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2659trl c2659trr
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2659t⟩
theorem c2659tll_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tll.values = true := by
  decide +kernel
theorem c2659tlr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tlr.values = true := by
  decide +kernel
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2659tll c2659tlr (by decide +kernel) c2659tll_closed c2659tlr_closed
theorem c2659trl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659trl.values = true := by
  decide +kernel
theorem c2659trr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659trr.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2659trl c2659trr (by decide +kernel) c2659trl_closed c2659trr_closed
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 10280476477
noncomputable def c2660tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7fcc30c7c0c00c3c303033ccc
noncomputable def c2660tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7ff133c7cf13fc4c3d
noncomputable def c2660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2660tll c2660tlr
noncomputable def c2660trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf833eccfbf320ccb3323ccb03e
noncomputable def c2660trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfc3fb3fe033c3cf
noncomputable def c2660tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2660trl c2660trr
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2660t⟩
theorem c2660tll_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tll.values = true := by
  decide +kernel
theorem c2660tlr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tlr.values = true := by
  decide +kernel
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2660tll c2660tlr (by decide +kernel) c2660tll_closed c2660tlr_closed
theorem c2660trl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660trl.values = true := by
  decide +kernel
theorem c2660trr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660trr.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2660trl c2660trr (by decide +kernel) c2660trl_closed c2660trr_closed
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 10283676477
noncomputable def c2661tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f0c40f1c3c7cccff30c0c00c3c30f030c31
noncomputable def c2661tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332f3f7ffdffc7c3d33f7032
noncomputable def c2661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2661tll c2661tlr
noncomputable def c2661trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcfbc3e0cfb33effcb03e33cbcf23fc8c3e
noncomputable def c2661trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf3ffbffe33fbcfecff8ccf
noncomputable def c2661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2661trl c2661trr
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2661t⟩
theorem c2661tll_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tll.values = true := by
  decide +kernel
theorem c2661tlr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tlr.values = true := by
  decide +kernel
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2661tll c2661tlr (by decide +kernel) c2661tll_closed c2661tlr_closed
theorem c2661trl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661trl.values = true := by
  decide +kernel
theorem c2661trr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661trr.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2661trl c2661trr (by decide +kernel) c2661trl_closed c2661trr_closed
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 10296476477
noncomputable def c2662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f1fcfc7f0f1003c4f0f10cfc4f0ccfc330300c000c0f030fc0333031
noncomputable def c2662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3fc3cfffccbc03e00f3c3f32cfccbc032cc3f4c03203cc8ff32
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2662t⟩
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tl.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tr.values = true := by
  decide +kernel
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 10299676477
noncomputable def c2663tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f13cc40f1ff33f0cf330c31f033ff03033f3000c3c30f3c0f0c
noncomputable def c2663tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb332fff7cfd3ff7032fcf7c3d3cf7ff1f3c4ff130f4cfd
noncomputable def c2663tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2663tll c2663tlr
noncomputable def c2663trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe3cfbf3e0cfbff2c0fb33ecfcbcf20fcb0f2fcc80f233c8ff2
noncomputable def c2663trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033cffefff83fe33fbcfecffb0cf
noncomputable def c2663tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2663trl c2663trr
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2663t⟩
theorem c2663tll_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tll.values = true := by
  decide +kernel
theorem c2663tlr_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tlr.values = true := by
  decide +kernel
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2663tll c2663tlr (by decide +kernel) c2663tll_closed c2663tlr_closed
theorem c2663trl_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663trl.values = true := by
  decide +kernel
theorem c2663trr_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663trr.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2663trl c2663trr (by decide +kernel) c2663trl_closed c2663trr_closed
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 11714076477
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c3d33f4ffd30c40f100c3c3030330f1
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0c0f303c3c83f2cfc8f03
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 14085276477
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff33f7032c038c3103c4c0c00c3c3033330f1
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 14091676477
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff03233f4032c038c3103c4c0c00c3c3033330f1
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 14104476477
noncomputable def c2667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff33f7032c038c3103c4c0c00c3c3033330f1
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2667t⟩
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  decide +kernel
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 14107676477
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4ccc00c3c303033ccc
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffc32f3f703230cb00e
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 14120476477
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff33f7032c0f8c3103c4c0c00c3c3033330f1
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 14123676477
noncomputable def c2670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4ccc00c3c303033ccc
noncomputable def c2670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff03ef3f703230c83ff
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2670t⟩
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tl.values = true := by
  decide +kernel
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tr.values = true := by
  decide +kernel
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 14136476477
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f330c3103c7c0c00c3c303030ccc
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fff032f3c4cfdf3f703e
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 14139676477
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f4c3103c70f1f030ccc00c3c303033ccc
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc0f8cffc0c8cf2f3cbcff
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 15362076477
noncomputable def c2673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffccfdc0c83ff30c40f100c3c3030330f1
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2673t⟩
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  decide +kernel
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 16645276477
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff03233f40323338c3103c700c00c3c3030330f1
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 16651676477
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff00e00cb03233380f1c3c4c0c00c3c3030c4cfd
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 16654876477
noncomputable def c2676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c303033c31
noncomputable def c2676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff03f30c8ccef3383ff
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2676t⟩
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tl.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tr.values = true := by
  decide +kernel
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 16661276477
noncomputable def c2677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c730c30c40f1c030c0c00c3c30003030c
noncomputable def c2677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff03c8c0e33f4032c0c8cce
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2677t⟩
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tl.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tr.values = true := by
  decide +kernel
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 16667676477
noncomputable def c2678tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c4f31ff33f0cf330c31f033ff03033f3000c3c30f3c0f0c
noncomputable def c2678tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd00cbcfd3cf4cfd3ff4ff1ffc4cf103c70f1f3c4c3d
noncomputable def c2678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2678tll c2678tlr
noncomputable def c2678trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ecc38c0e003b00ef03bf32c3cb33230cbc323ccb3f2
noncomputable def c2678trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff03ff0ffcfff3ce3f38ccefc3b0cef33bfce
noncomputable def c2678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2678trl c2678trr
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2678t⟩
theorem c2678tll_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tll.values = true := by
  decide +kernel
theorem c2678tlr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tlr.values = true := by
  decide +kernel
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2678tll c2678tlr (by decide +kernel) c2678tll_closed c2678tlr_closed
theorem c2678trl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678trl.values = true := by
  decide +kernel
theorem c2678trr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678trr.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2678trl c2678trr (by decide +kernel) c2678trl_closed c2678trr_closed
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 16670876477
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2c0c8cfdf3f7c32c3c7c3103c4c0c00c3c3030c7c3d
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff3cfc33fccfcc3f333bccef0fff3f
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 16677276477
noncomputable def c2680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcfec0c8cfe0ffccfd03c70f1f030030f0c0c0c30c7cfd
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2680t⟩
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  decide +kernel
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 16680476477
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfd30c7c3100c3c3030300f1
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0f8cfef3fbcff
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 16683676477
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c303033c31
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfef0cbc3e33f83ff
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 16686876477
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c303033c31
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc3ff0c8cfef3f83ff
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 16699676477
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdc0c8cfdf3f4ffd30c40f100c3c3030330f1
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3ffcffefff83fff3f83fecfc8ff233fb3fe
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 16702876477
noncomputable def c2685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccfdc0c8cfe30c40f100c3c3030330f1
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2685t⟩
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  decide +kernel
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 17986076477
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13033c0c00c3030f0c0c31
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccfff3f7032f00fcff
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 18050076477
noncomputable def c2687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f703130c7c3000c0c3030300f1
noncomputable def c2687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffffc3f0ff3c3f00c3c33f0ccff
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2687t⟩
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tl.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tr.values = true := by
  decide +kernel
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 18114076477
noncomputable def c2688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f4c3100c3c3030300f1
noncomputable def c2688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2688t⟩
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tl.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tr.values = true := by
  decide +kernel
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 18306076477
noncomputable def c2689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f7c0c00c3c303030c31
noncomputable def c2689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff00fc3f33fc3ff
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2689t⟩
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tl.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tr.values = true := by
  decide +kernel
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 18626076477
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f4c3100c3c3030300f1
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 18690076477
noncomputable def c2691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c303033c31
noncomputable def c2691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2691t⟩
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tl.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tr.values = true := by
  decide +kernel
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 18754076477
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c303033c31
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0cbc33f0ffcff
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 19010076477
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f4c3100c3c3030300f1
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 20610076477
noncomputable def c2694t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4db1a53015401be67c0004db1a2301540000e080043e6d8bd0028f9b63140004daf4032a8e000de54aa380002810000000ca04002800050c000000006014728000180000a37cdaa00003e6d795
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf300def9b40018000), (unpackWindows 4 3 5 0x154551c0028000), c2694t⟩
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694t.values = true := by
  decide +kernel
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 20866076477
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf40ca04002b6336a82a8e0000a040000003281000a0001430002b5e850c0000000060147280001800000d7a06000028df36a8
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x554db19d7015536bea880004daf403015401be67caaac66d8bd0000f9b5e54000466d7952aaaf9b62f40550000382
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083978645) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b198df39b6336bc037c66d7cdad7a00018000), (unpackWindows 4 3 5 0x154551c0028000), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083978645) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
