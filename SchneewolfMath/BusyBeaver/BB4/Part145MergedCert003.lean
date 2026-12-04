import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2696M : Machine 4 := unpackMachine4 20930076477
noncomputable def c2696tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35e8281000a37c5aa0aa380002810000000ca04002c5af9a0000000006014728000180000a0001430002be6f9a0
noncomputable def c2696tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15401be27c00045af4030000f9bd00c0004df37952a8e000de540003e2d7950000d7cde540550000382
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81691265) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4df36be637c5f37c5af00def8b40018000), (unpackWindows 4 3 5 0x154551c0028000), c2696t⟩
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tl.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tr.values = true := by
  decide +kernel
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81691265) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 21058076477
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x116bd00c055006f89f0000f42100c05500003820000842100c00035e84032a8e000de54aa380002810000000ca04002800050c000000006014728000180000a37c5aa00003e2d795
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xdf18b5e01bdf16b5e87a1084200018000), (unpackWindows 4 3 5 0x154551c0028000), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 21698076477
noncomputable def c2698t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x116bd20c055006f89f0000f4a520c0550000382000094a520c00035e94832a8e000de54aa380002810000000ca04002800050c000000006014728000180000a37c5aa00003e2d795
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xdf18b5e01bdf16b5e97a5294a40018000), (unpackWindows 4 3 5 0x154551c0028000), c2698t⟩
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698t.values = true := by
  decide +kernel
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 21765276477
noncomputable def c2699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff103fc70ff1003c43031cc0c700f13cf3033ccccf33000c000c0f0300c033f3cc
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3ff00ffcc0cef033b03ff000c830fdcc3f4fff10ffc73ff1fffc4c032
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2699t⟩
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tl.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 21771676477
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff1c3fc4cff1c03c73031003c40ff1fcf3333cc3cf30300c000c0f0300cf303031
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3ff00ffcc0cef033b03ff300cb30fd000cbfff1cffc4fff10c3f7000e
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 21774876477
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c40ff1cc0c400f1303c433cc3cf30300c000c0f030cc033f3cc
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fffc3fff033b003f00fff30fd300cbfff1cffc4fff10c3f4c0ce
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 21787676477
noncomputable def c2702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc73ff1fc3c400f13c3c40ff1fcf3033cc3cf30300c000c0f030fc0333031
noncomputable def c2702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3fff033bf3323033803ffccccbc0320cccb30fdfffc430fd300c8f332
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2702t⟩
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702tl.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702tr.values = true := by
  decide +kernel
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 21797276477
noncomputable def c2703tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc7f3cccc0c400f1cc03033cc000c0f0300c030f3cc
noncomputable def c2703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fffc0fe00ffcc3ffcc3f4c0323ffc7fff10c3f4c0fe
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2703t⟩
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tl.values = true := by
  decide +kernel
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tr.values = true := by
  decide +kernel
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 21800476477
noncomputable def c2704tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff13cfc7f3f10cfc73031003c733f13cf33f0cc0cf30300c000c0f0303c333f3cc
noncomputable def c2704tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ff00ffcc3ff303fcc0fef03fbc0ff300c830fdcc3f7fff1cffc4fff1cc0f7c03e
noncomputable def c2704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2704tl c2704tr
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2704t⟩
theorem c2704tl_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704tl.values = true := by
  decide +kernel
theorem c2704tr_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704tr.values = true := by
  decide +kernel
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2704tl c2704tr (by decide +kernel) c2704tl_closed c2704tr_closed
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 21803676477
noncomputable def c2705tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28df36a12a0e000de562b380037958ace0000a05ad6d6f5c5c2a0e0000a0400000032816b5af9d7170056806fc4c2b5af9d71716728000180000000006010728000180000a0001030ad6d6f5c5c
noncomputable def c2705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc4560000e0b71580003828ee37adebb63b8ceb7aed6e237adebb405400003826b5b7addb84056deb76e12b5b7addb84ad6ceb76e18ee237ceab4056ceb76e16b5b3addb85b88ceb7aed
noncomputable def c2705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1892081941165) c2705tll c2705tlr
noncomputable def c2705trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x371ddeb78d66b717ade35b11ddeb78d6c4773ade35b71d8df38d66b713ade35b71dceb78d66b7037ce359b88806fdce8ee201bf73b11d80038be8ee20001638adc00038bedc76000e2fb11d8df38d6
noncomputable def c2705trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc4775bd6f1f71dd6f5bc72b715bd6f1f11dbe75bc7dc76f9d6f1dadc56f5bc72b70f9d6f1f115806f99fdc5601be67e3b8d6f5dde8ee2f9d7779b88d6f5dde015001be67dadc3e75bc7
noncomputable def c2705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1892132806110) c2705trl c2705trr
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1892067313038) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd6f3adeb7abe751be601bc0018000), (unpackWindows 16 3 5 0xdc7788edadc15b88ee2dc45ad695ad015bb8af11580a88ace541c0028000), c2705t⟩
theorem c2705tll_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tll.values = true := by
  decide +kernel
theorem c2705tlr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tlr.values = true := by
  decide +kernel
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1892081941165) c2705tll c2705tlr (by decide +kernel) c2705tll_closed c2705tlr_closed
theorem c2705trl_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705trl.values = true := by
  decide +kernel
theorem c2705trr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705trr.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1892132806110) c2705trl c2705trr (by decide +kernel) c2705trl_closed c2705trr_closed
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1892067313038) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 21816476477
noncomputable def c2706tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc433f1ccfc4f0f1cc0c400f1fc3c4f3ccfc33033ccfc03000303c0c0300c3c333f3cc
noncomputable def c2706tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ff00ffcc3ff303fbc032f00fbc0fecc3f7fff10c3f73ff103fc43ff13ffc4c032
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2706t⟩
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tl.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tr.values = true := by
  decide +kernel
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 23045276477
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffd03c70f133f40cc0f3000c00c3c303030c31
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffcfff0f3b3ce0ffcff200383f200cb032cfc80ce
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 23051676477
noncomputable def c2708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd00c8cfdf3f4ffd30c40f100c3c3030330f1
noncomputable def c2708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fff3ce0fff3ff00380ce0fcb3f23fc83ce
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2708t⟩
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  decide +kernel
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 23054876477
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffd30c40f100c3c3030330f1
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fc3ffcffc3ce0fcb3f23fcb3ce
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 23061276477
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55b6b5ac52a26dad6b14055806dac50001170ca04a8380036952a2636d6b14002d62e40c2a0e0000a04000562e180000000006010728000180000a00010300000003281
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5436b58cf01515ad633c0028db58af01515ac66e8054006d89f000b5ad62bc0028db15a2000b5ac568800036b17162a275ad6b14054000038200015ac5c5805436b19ba
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23042153157) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56b56d6a36d6b58b6b1ac5c01b40018000), (unpackWindows 4 3 5 0x150541c0028000), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23042153157) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 23067676477
noncomputable def c2711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c4f31ff33f0cf330c31f033ff03033f3000c3c30f3c0f0c
noncomputable def c2711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0323ff4cfdf3f7ffd30f4ff1ffc4cf103c70f1f3c4f3d
noncomputable def c2711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2711tll c2711tlr
noncomputable def c2711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e0038ff2ffcb00e0fcbf32c3cb332f0c83323ccb3f2
noncomputable def c2711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffc0ffc3ff3ff3f383cecf3bf0ecc38f0ec33bfce
noncomputable def c2711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2711trl c2711trr
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2711t⟩
theorem c2711tll_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tll.values = true := by
  decide +kernel
theorem c2711tlr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tlr.values = true := by
  decide +kernel
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2711tll c2711tlr (by decide +kernel) c2711tll_closed c2711tlr_closed
theorem c2711trl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711trl.values = true := by
  decide +kernel
theorem c2711trr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711trr.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2711trl c2711trr (by decide +kernel) c2711trl_closed c2711trr_closed
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 23080476477
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3c4cfdf3f4c3100c3c3030300f1
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffcff83ffcffcff2c0c83f2cfc83fe
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 23083676477
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c83f2fff7cfd3ff7032c3c7c3103c4c0c00c3c3030c4cfd
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3ffbffecfffcfe0ffbc3e3fcbff233fb3fe
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 23086876477
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffd30c40f100c3c3030330f1
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc3fe0fcb3f23fcb3fe
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 23099676477
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3c4cfdf3f4c3100c3c3030300f1
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffcff83ffcffcff2c0c83f2cfc83fe
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 24706076477
noncomputable def c2716tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc03f30cfcc0ff30c3cc0cf30000c0f03003cc3cf30
noncomputable def c2716tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4ff0cffc333031f3c303f0c03c330f0c33c333f0c
noncomputable def c2716tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2716tlll c2716tllr
noncomputable def c2716tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f4fcf1ff3c430fdf33c43cf1033c70cf1333c73cf1
noncomputable def c2716tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fd3f3f7fcfd0cff43cfdc33f4ccfdf33f73cfd
noncomputable def c2716tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2716tlrl c2716tlrr
noncomputable def c2716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2716tll c2716tlr
noncomputable def c2716trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc80ff2c3fc8cff2c0fc8c3f2cfff4c03200fcbc3f2
noncomputable def c2716trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f0ff3c303f0f0fc30cf0f33c3c0f0cc3c3f0f0cf3c3
noncomputable def c2716trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c2716trll c2716trlr
noncomputable def c2716trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccffcc3fff0ffc33fffff0c03ff0ff0f3fc33ff0f03ff
noncomputable def c2716trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0ffff3fff3fffccffffcffc0fffc3fffcfff
noncomputable def c2716trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62463) c2716trrl c2716trrr
noncomputable def c2716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249795) c2716trl c2716trr
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2716t⟩
theorem c2716tlll_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tlll.values = true := by
  decide +kernel
theorem c2716tllr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tllr.values = true := by
  decide +kernel
theorem c2716tll_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2716tlll c2716tllr (by decide +kernel) c2716tlll_closed c2716tllr_closed
theorem c2716tlrl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tlrl.values = true := by
  decide +kernel
theorem c2716tlrr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tlrr.values = true := by
  decide +kernel
theorem c2716tlr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2716tlrl c2716tlrr (by decide +kernel) c2716tlrl_closed c2716tlrr_closed
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2716tll c2716tlr (by decide +kernel) c2716tll_closed c2716tlr_closed
theorem c2716trll_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trll.values = true := by
  decide +kernel
theorem c2716trlr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trlr.values = true := by
  decide +kernel
theorem c2716trl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c2716trll c2716trlr (by decide +kernel) c2716trll_closed c2716trlr_closed
theorem c2716trrl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trrl.values = true := by
  decide +kernel
theorem c2716trrr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trrr.values = true := by
  decide +kernel
theorem c2716trr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62463) c2716trrl c2716trrr (by decide +kernel) c2716trrl_closed c2716trrr_closed
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249795) c2716trl c2716trr (by decide +kernel) c2716trl_closed c2716trr_closed
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 181468477
noncomputable def c2717tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c0c3003c0cf0
noncomputable def c2717tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4fcc3030cccf333fcc
noncomputable def c2717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2717tll c2717tlr
noncomputable def c2717trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cdcfc4ff1ffc70cd
noncomputable def c2717trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fec0c803ec0fb0fe
noncomputable def c2717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2717trl c2717trr
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2717t⟩
theorem c2717tll_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tll.values = true := by
  decide +kernel
theorem c2717tlr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tlr.values = true := by
  decide +kernel
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2717tll c2717tlr (by decide +kernel) c2717tll_closed c2717tlr_closed
theorem c2717trl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717trl.values = true := by
  decide +kernel
theorem c2717trr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717trr.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2717trl c2717trr (by decide +kernel) c2717trl_closed c2717trr_closed
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 2690292477
noncomputable def c2718tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c2718tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300fccc3cc0f2333cb300303334cccd033c4ccf130334c032
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2718t⟩
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 2) c2718tl.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 2) c2718tr.values = true := by
  decide +kernel
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 2) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 3970292477
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c030330c300c43330000c3303000cc33330
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f333cb3003cc03cc032303340ccd33334c0f2
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 5250292477
noncomputable def c2720tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x155fb3ba8a8000ba8c9430aa38072ea0000aceea2a00006a3218000000000600e828000180ad8a0000600002800050c
noncomputable def c2720tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x318c6a32c542ab1a8cb153eac6a32c545631a8cb1500556a32c54000b2eea2a155fcbba8a8c57f2eea2a2bf56a32c54
noncomputable def c2720tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3392944187560) c2720tlll c2720tllr
noncomputable def c2720tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x315f818c5742aaa01cbb63eaa8072ed8557e06315d15570e4ced8faaa0033b61557018ced8c55c0633b631570e4ced8
noncomputable def c2720tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7751915556c00018354740003915556c000e4540000003281c57e39315d14740000281556c0000a040004643281
noncomputable def c2720tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1468759590260) c2720tlrl c2720tlrr
noncomputable def c2720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732963065560) c2720tll c2720tlr
noncomputable def c2720trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55019dd55faab2677ee558ac99dfb9c62b2677ee718ab19dfb92aaac677ee7eaab19dfb9562ac677ee4aaac99dfb9
noncomputable def c2720trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382faabdd465f558af75197dc62bdd465f6aeb007267501543977556bf50e5dd55abac00319d4aaaf75197d
noncomputable def c2720trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3020705881429) c2720trll c2720trlr
noncomputable def c2720trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaaab3ba747c631dd46b28aa38000403faaa0002ccfeac7751acaafd401caac80557751aca2ab1dd46b2958c7751aca
noncomputable def c2720trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31570e5db6b555c0676daf157019db6b555c3976daf18acbba747c62acee9d1caaacbba747562b2ee9d1feaa8003b4b
noncomputable def c2720trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480341563207) c2720trrl c2720trrr
noncomputable def c2720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3020704238258) c2720trl c2720trr
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22832078109) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1cba06765dd33bad46401cbba88e4c031800300018000), (unpackWindows 19 3 5 0x18afd55fe3185631f560aac2ab6c62aac57eaa9555c55caababf500aa51d0551c0028000), c2720t⟩
theorem c2720tlll_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tlll.values = true := by
  decide +kernel
theorem c2720tllr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tllr.values = true := by
  decide +kernel
theorem c2720tll_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3392944187560) c2720tlll c2720tllr (by decide +kernel) c2720tlll_closed c2720tllr_closed
theorem c2720tlrl_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tlrl.values = true := by
  decide +kernel
theorem c2720tlrr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tlrr.values = true := by
  decide +kernel
theorem c2720tlr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1468759590260) c2720tlrl c2720tlrr (by decide +kernel) c2720tlrl_closed c2720tlrr_closed
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732963065560) c2720tll c2720tlr (by decide +kernel) c2720tll_closed c2720tlr_closed
theorem c2720trll_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720trll.values = true := by
  decide +kernel
theorem c2720trlr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720trlr.values = true := by
  decide +kernel
theorem c2720trl_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3020705881429) c2720trll c2720trlr (by decide +kernel) c2720trll_closed c2720trlr_closed
theorem c2720trrl_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720trrl.values = true := by
  decide +kernel
theorem c2720trrr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720trrr.values = true := by
  decide +kernel
theorem c2720trr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480341563207) c2720trrl c2720trrr (by decide +kernel) c2720trrl_closed c2720trrr_closed
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3020704238258) c2720trl c2720trr (by decide +kernel) c2720trl_closed c2720trr_closed
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22832078109) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2722M : Machine 4 := unpackMachine4 9090292477
noncomputable def c2722tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000f80ca04002d1947a8000b0bd1ea14740000281000a0001430002d1f050c00000000600e828000180000147c0600aa38070ba0
noncomputable def c2722tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa9d19463f2aa70bd18fc055328f9c201557a3e708aa380004030154ca329340555e8ca4d0000ca3e0540005e8f8150154385e8740550000382
noncomputable def c2722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1405528061973) c2722tl c2722tr
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x385e17a5194a3e001c2f47b28fbd18ca300018000), (unpackWindows 5 3 5 0xaa51d0551c0028000), c2722t⟩
theorem c2722tl_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722tl.values = true := by
  decide +kernel
theorem c2722tr_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722tr.values = true := by
  decide +kernel
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1405528061973) c2722tl c2722tr (by decide +kernel) c2722tl_closed c2722tr_closed
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 11650292477
noncomputable def c2723tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c3e01cbac0002cb7250c2a8e01cb680002cb767a800012dc8600002800050c00000000600e828000180000167c8600002d9f250c
noncomputable def c2723tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1bb3e4540003e432810001b90ca054740003915000b6ecb70147400002812c3f6ecbac0b0fcb76eb0000b2ecb7000000003281
noncomputable def c2723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760154369712) c2723tll c2723tlr
noncomputable def c2723trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x154396eb280586edd97d01540000e080556ecfaca0161bb33f840580e5d97d0154396ec740580e4cfe10161d933f84058765d97d
noncomputable def c2723trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aab6ec99bc0556eccc572aaa01c99bcaaacbb266f2aab2dd98fc0550e4cc572a8e000100c002c99882b000b66620ac055764cc57
noncomputable def c2723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22941121226) c2723trl c2723trr
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124107029) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x6eddecba3977b2d8e5b96ed6eca5d94b72b3e401cb767eeccec9839300018000), (unpackWindows 6 3 5 0x5800aa51d0551c0028000), c2723t⟩
theorem c2723tll_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723tll.values = true := by
  decide +kernel
theorem c2723tlr_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723tlr.values = true := by
  decide +kernel
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760154369712) c2723tll c2723tlr (by decide +kernel) c2723tll_closed c2723tlr_closed
theorem c2723trl_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723trl.values = true := by
  decide +kernel
theorem c2723trr_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723trr.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22941121226) c2723trl c2723trr (by decide +kernel) c2723trl_closed c2723trr_closed
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124107029) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 14210292477
noncomputable def c2724tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c330f0cc00330000c330303c0c30330
noncomputable def c2724tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c30f00c00c30fcf03ccc3f3303c3c0300c
noncomputable def c2724tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c2724tlll c2724tllr
noncomputable def c2724tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c300f0cc3c30f30cf0c30330cccc33f30c
noncomputable def c2724tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c4ccf1f33c40cf1300c400f1c03c70cf1
noncomputable def c2724tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249612) c2724tlrl c2724tlrr
noncomputable def c2724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2724tll c2724tlr
noncomputable def c2724trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc333730cd03337c0cd3f3c7fcf13033430cd
noncomputable def c2724trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c833cdccf34fccdf33343ccdcf337fccd
noncomputable def c2724trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2724trll c2724trlr
noncomputable def c2724trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cb0cf2333cbc0f2003cb00f2303c80cf2
noncomputable def c2724trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff333f0c3ff303fc0fcb30030c0fc333f
noncomputable def c2724trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2724trrl c2724trrr
noncomputable def c2724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2724trl c2724trr
noncomputable def c2724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2724tl c2724tr
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2724t⟩
theorem c2724tlll_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tlll.values = true := by
  decide +kernel
theorem c2724tllr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tllr.values = true := by
  decide +kernel
theorem c2724tll_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c2724tlll c2724tllr (by decide +kernel) c2724tlll_closed c2724tllr_closed
theorem c2724tlrl_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tlrl.values = true := by
  decide +kernel
theorem c2724tlrr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tlrr.values = true := by
  decide +kernel
theorem c2724tlr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249612) c2724tlrl c2724tlrr (by decide +kernel) c2724tlrl_closed c2724tlrr_closed
theorem c2724tl_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2724tll c2724tlr (by decide +kernel) c2724tll_closed c2724tlr_closed
theorem c2724trll_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trll.values = true := by
  decide +kernel
theorem c2724trlr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trlr.values = true := by
  decide +kernel
theorem c2724trl_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2724trll c2724trlr (by decide +kernel) c2724trll_closed c2724trlr_closed
theorem c2724trrl_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trrl.values = true := by
  decide +kernel
theorem c2724trrr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trrr.values = true := by
  decide +kernel
theorem c2724trr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2724trrl c2724trrr (by decide +kernel) c2724trrl_closed c2724trrr_closed
theorem c2724tr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2724trl c2724trr (by decide +kernel) c2724trl_closed c2724trr_closed
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2724tl c2724tr (by decide +kernel) c2724tl_closed c2724tr_closed
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 15490292477
noncomputable def c2725tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030cfc030030cfccc333303ccc0300cf0cc3033030cc3f030000c3303000cc03330
noncomputable def c2725tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c700f13c3c70cf13c0c7f30c300c7330cf0c30330c3cc3000f1
noncomputable def c2725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2725tll c2725tlr
noncomputable def c2725trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccdcf334fccdf33370ccd333343ccdfc337c0cd3c337fcf1cf3c4fcf1303340ccd
noncomputable def c2725trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff333f0c0ffccf2cc00f303fc33cbc0f2033cb00f2f00c800f2303c8ccf2
noncomputable def c2725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2725trl c2725trr
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2725t⟩
theorem c2725tll_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725tll.values = true := by
  decide +kernel
theorem c2725tlr_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725tlr.values = true := by
  decide +kernel
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2725tll c2725tlr (by decide +kernel) c2725tll_closed c2725tlr_closed
theorem c2725trl_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725trl.values = true := by
  decide +kernel
theorem c2725trr_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725trr.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2725trl c2725trr (by decide +kernel) c2725trl_closed c2725trr_closed
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 16770292477
noncomputable def c2726tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc30c30cf0c30030cfccc0300cc0c333330f0cc03330c0cc00030cc0c0033030cc0f330
noncomputable def c2726tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd3f3c7fcf10f3c4ccf1f33c73cf1033c400f1c03c4c0313cc33f30cf00c70cf1
noncomputable def c2726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c2726tll c2726tlr
noncomputable def c2726trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f2c03c8c0f2fc0c8c0323c0c800f23f3343ccdcf334cccd033370ccdf3337fccd
noncomputable def c2726trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccff333fcc0fff0030c0fff03fff3cbccf23f3cb0cf2fc3c80cf2333cb3003
noncomputable def c2726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2726trl c2726trr
noncomputable def c2726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2726tl c2726tr
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2726t⟩
theorem c2726tll_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726tll.values = true := by
  decide +kernel
theorem c2726tlr_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726tlr.values = true := by
  decide +kernel
theorem c2726tl_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c2726tll c2726tlr (by decide +kernel) c2726tll_closed c2726tlr_closed
theorem c2726trl_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726trl.values = true := by
  decide +kernel
theorem c2726trr_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726trr.values = true := by
  decide +kernel
theorem c2726tr_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2726trl c2726trr (by decide +kernel) c2726trl_closed c2726trr_closed
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2726tl c2726tr (by decide +kernel) c2726tl_closed c2726tr_closed
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 18050292477
noncomputable def c2727tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x15c4522830000500000a0c3d85400002830f605000003000000000000c007205000003003c81400000c00000071148300
noncomputable def c2727tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x61528c7e06970f61549f70a4400528c7e06970000549f7112854a1c00d27c80a5cf00349f206973c00d27c80f61549f71128
noncomputable def c2727tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90739777511200) c2727tllll c2727tlllr
noncomputable def c2727tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2973df70c7d80a5cf45231f606973d148c7d80a5cf0d231f602973c000c7d81a5cf00031f606973c348c7d80a69a49f81a5c14a6927e06971529a49f81a5c0052927e06971529a31f81a5c29a68c7e06971a69a31f81a5c6152927e06971a69a49f81a5c
noncomputable def c2727tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90822216784476) c2727tlll c2727tllr
noncomputable def c2727tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5cf2000001404f61571148a7c2872000001405a5cf71149f602973c00d27d81a5cf00349f602973dc4527d80f61500348a7c
noncomputable def c2727tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x528349f707573d80000d21500001f7114854a1c80000d215000000003140400004520c5015cf600000303573c80000d215
noncomputable def c2727tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408846526842113) c2727tlrll c2727tlrlr
noncomputable def c2727tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x69a5c349f80f552970d27e03d29a5c349f80f5a69770c7e03d54a5dc31f80f4a69770c7e03d14a5c349f80f5a69748c7e03d54a5d231f80f4a69748c7e03d69a5c031f80f4529700c7e03d54a5c031f80f4a69700c7e03d14a5d231f80f4529770c7e03d
noncomputable def c2727tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 428028071500829) c2727tlrl c2727tlrr
noncomputable def c2727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 463785563463520) c2727tll c2727tlr
noncomputable def c2727trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5cf60349f55c573d87dc455495cf61f711495573d849f70c4554a5d149f80f4a6974527e03d69a5d149f80f573d80000d549
noncomputable def c2727trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x61528349f5dc8014a7dc4574a61529f7115d29854a000007025cf6000d231f573d871148c7d0052800001c09854a0000d74a
noncomputable def c2727trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408847687079281) c2727trlll c2727trllr
noncomputable def c2727trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x69a68349f5e09529a0d27d78229a68349f5e09a69a70c7d78254a69c31f5e08a69a70c7d78214a68349f5e09a69a48c7d78254a69231f5e08a69a48c7d78269a68031f5e08529a00c7d78254a68031f5e08a69a00c7d78214a69231f5e08529a70c7d782
noncomputable def c2727trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 428029011023730) c2727trll c2727trlr
noncomputable def c2727trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2973df711612ca5cf0000d84b6973c0003612c529749f70f476973dc45260cda5cf49f7183354a5d27dc3d1da5cf000018332973c0000200d529700000f0f14a1c0000200d529a4527d78229a69149f5e09a69a4527d78254a1c0000200da5cf00349833
noncomputable def c2727trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x69a5dc4523dfd529771148f7f29a5dc4523dfca69700348f7f69a5df70c3dfd529700348f7f69a5c00d23dfda69745230f7f69a5c348c3dfca69745230f7f69a5c000c3dfca5cf0d27d8732973d149f61cca69700030f7f29a5c348c3dfca6977dc30f7f
noncomputable def c2727trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 463785563543627) c2727trrl c2727trrr
noncomputable def c2727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90822538680194) c2727trl c2727trr
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90809653780541) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x1149f0d27dc31f48c7c031f49f71c45200349f7117dc31148c0d230000c0000c0000), (unpackWindows 20 3 6 0x69a68a69a54a68529a5cf61a69729a5d529714a5cf6156973ca5cf61528014a5cf20a1c854a1c5287000140000), c2727t⟩
theorem c2727tllll_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tllll.values = true := by
  decide +kernel
theorem c2727tlllr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlllr.values = true := by
  decide +kernel
theorem c2727tlll_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90739777511200) c2727tllll c2727tlllr (by decide +kernel) c2727tllll_closed c2727tlllr_closed
theorem c2727tllr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tllr.values = true := by
  decide +kernel
theorem c2727tll_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90822216784476) c2727tlll c2727tllr (by decide +kernel) c2727tlll_closed c2727tllr_closed
theorem c2727tlrll_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlrll.values = true := by
  decide +kernel
theorem c2727tlrlr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlrlr.values = true := by
  decide +kernel
theorem c2727tlrl_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408846526842113) c2727tlrll c2727tlrlr (by decide +kernel) c2727tlrll_closed c2727tlrlr_closed
theorem c2727tlrr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlrr.values = true := by
  decide +kernel
theorem c2727tlr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 428028071500829) c2727tlrl c2727tlrr (by decide +kernel) c2727tlrl_closed c2727tlrr_closed
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 463785563463520) c2727tll c2727tlr (by decide +kernel) c2727tll_closed c2727tlr_closed
theorem c2727trlll_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trlll.values = true := by
  decide +kernel
theorem c2727trllr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trllr.values = true := by
  decide +kernel
theorem c2727trll_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408847687079281) c2727trlll c2727trllr (by decide +kernel) c2727trlll_closed c2727trllr_closed
theorem c2727trlr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trlr.values = true := by
  decide +kernel
theorem c2727trl_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 428029011023730) c2727trll c2727trlr (by decide +kernel) c2727trll_closed c2727trlr_closed
theorem c2727trrl_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trrl.values = true := by
  decide +kernel
theorem c2727trrr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trrr.values = true := by
  decide +kernel
theorem c2727trr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 463785563543627) c2727trrl c2727trrr (by decide +kernel) c2727trrl_closed c2727trrr_closed
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90822538680194) c2727trl c2727trr (by decide +kernel) c2727trl_closed c2727trr_closed
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90809653780541) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 21890292477
noncomputable def c2728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c030330c300c43330000c3303000cc33330
noncomputable def c2728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333f333cb3003cc0fcc032303340ccd33334c0f2
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2728t⟩
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728tl.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728tr.values = true := by
  decide +kernel
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 24450292477
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf130334330c300c400f10ccc33330000c3303000cc0300c
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0ff333ff33c3cc0ff333f333cb300333334c032303c833c3
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 130308477
noncomputable def c2730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb00d03370cdc0c40f100c0c3030330f1
noncomputable def c2730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330cf32f0c8332cccbf32
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2730t⟩
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tl.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tr.values = true := by
  decide +kernel
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 130316477
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0cc03c3370320c0c0f1c3c4c0c00c0c30c0c40cd
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 181548477
noncomputable def c2732tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c2732tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7fccc0c40f10f333ccc330cccf330fcc
noncomputable def c2732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2732tll c2732tlr
noncomputable def c2732trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303200fb3fd3ff7ffd03f70fdcfc4ff1ffc43fd
noncomputable def c2732trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c2732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2732trl c2732trr
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2732t⟩
theorem c2732tll_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tll.values = true := by
  decide +kernel
theorem c2732tlr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tlr.values = true := by
  decide +kernel
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2732tll c2732tlr (by decide +kernel) c2732tll_closed c2732tlr_closed
theorem c2732trl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732trl.values = true := by
  decide +kernel
theorem c2732trr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732trr.values = true := by
  decide +kernel
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2732trl c2732trr (by decide +kernel) c2732trl_closed c2732trr_closed
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 24450356477
noncomputable def c2733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ff3c3300c3c33f0f0fdc3c40fdc0c403030c0c0c03c7032
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2733t⟩
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  decide +kernel
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 133572477
noncomputable def c2734tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc000c30333f000c0c300fc0ff0
noncomputable def c2734tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4fccf3303cccf33fcc
noncomputable def c2734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2734tll c2734tlr
noncomputable def c2734trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fdcfc4ff1ffc70fd
noncomputable def c2734trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3cecf380cec0c800ec03b0ce
noncomputable def c2734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2734trl c2734trr
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2734t⟩
theorem c2734tll_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tll.values = true := by
  decide +kernel
theorem c2734tlr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tlr.values = true := by
  decide +kernel
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2734tll c2734tlr (by decide +kernel) c2734tll_closed c2734tlr_closed
theorem c2734trl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734trl.values = true := by
  decide +kernel
theorem c2734trr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734trr.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2734trl c2734trr (by decide +kernel) c2734trl_closed c2734trr_closed
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 136772477
noncomputable def c2735tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c2735tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4fccf3303cccf33fcc
noncomputable def c2735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2735tll c2735tlr
noncomputable def c2735trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff7ff10fc73f13fc403d
noncomputable def c2735trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3cecf380cefff7032c03b0ce
noncomputable def c2735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2735trl c2735trr
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2735t⟩
theorem c2735tll_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tll.values = true := by
  decide +kernel
theorem c2735tlr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tlr.values = true := by
  decide +kernel
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2735tll c2735tlr (by decide +kernel) c2735tll_closed c2735tlr_closed
theorem c2735trl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735trl.values = true := by
  decide +kernel
theorem c2735trr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735trr.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2735trl c2735trr (by decide +kernel) c2735trl_closed c2735trr_closed
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 139972477
noncomputable def c2736tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333ff030333f000c0c300fc0ff0
noncomputable def c2736tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c7fcc0f333cc3f33031
noncomputable def c2736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2736tll c2736tlr
noncomputable def c2736trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd3fc7ff103f43fd
noncomputable def c2736trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3cecf380cec0c800ec03b0ce
noncomputable def c2736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2736trl c2736trr
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2736t⟩
theorem c2736tll_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tll.values = true := by
  decide +kernel
theorem c2736tlr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tlr.values = true := by
  decide +kernel
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2736tll c2736tlr (by decide +kernel) c2736tll_closed c2736tlr_closed
theorem c2736trl_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736trl.values = true := by
  decide +kernel
theorem c2736trr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736trr.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2736trl c2736trr (by decide +kernel) c2736trl_closed c2736trr_closed
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 149572477
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03033cc0ffc333f003fc33ff000fc03f30cfcc03330000c33030cccc033f0
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f3b300333338c03230338c3ce03ff40cfd333f40ff1300c400f1303f4cffd
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 152772477
noncomputable def c2738tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c33333f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c2738tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc7c310cc7331ff330310f333cc3f30c31
noncomputable def c2738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2738tll c2738tlr
noncomputable def c2738trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c2738trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0ce0f3b3cec0cb00ecff4ffdfff40ce
noncomputable def c2738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2738trl c2738trr
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2738t⟩
theorem c2738tll_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tll.values = true := by
  decide +kernel
theorem c2738tlr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tlr.values = true := by
  decide +kernel
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2738tll c2738tlr (by decide +kernel) c2738tll_closed c2738tlr_closed
theorem c2738trl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738trl.values = true := by
  decide +kernel
theorem c2738trr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738trr.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2738trl c2738trr (by decide +kernel) c2738trl_closed c2738trr_closed
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 155972477
noncomputable def c2739tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330ff0ffc0c0cf3c03f000c0c3033c33f0
noncomputable def c2739tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1c0f43f1cfc4ff1c0c40f1cf30fccff330f1
noncomputable def c2739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2739tll c2739tlr
noncomputable def c2739trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c83323ff7ffdc3f43fdcff7032
noncomputable def c2739trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0fc03330fcc30f3b3cec0380cec338c03
noncomputable def c2739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2739trl c2739trr
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2739t⟩
theorem c2739tll_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tll.values = true := by
  decide +kernel
theorem c2739tlr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tlr.values = true := by
  decide +kernel
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2739tll c2739tlr (by decide +kernel) c2739tll_closed c2739tlr_closed
theorem c2739trl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739trl.values = true := by
  decide +kernel
theorem c2739trr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739trr.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2739trl c2739trr (by decide +kernel) c2739trl_closed c2739trr_closed
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 159172477
noncomputable def c2740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccffc0c0c33333f000c0c300fc0ff0
noncomputable def c2740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7031cf30fccff300f1
noncomputable def c2740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2740tll c2740tlr
noncomputable def c2740trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcefff7032c03b3fd03f70fd0ff4ffd
noncomputable def c2740trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc030f3b3ce300c303
noncomputable def c2740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2740trl c2740trr
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2740t⟩
theorem c2740tll_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tll.values = true := by
  decide +kernel
theorem c2740tlr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tlr.values = true := by
  decide +kernel
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2740tll c2740tlr (by decide +kernel) c2740tll_closed c2740tlr_closed
theorem c2740trl_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740trl.values = true := by
  decide +kernel
theorem c2740trr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740trr.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2740trl c2740trr (by decide +kernel) c2740trl_closed c2740trr_closed
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 165572477
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c703103c4fcc0f333ccff30cccffc0c0ccfc003030c03f03fc3ccc
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c3fecff80fec0cb03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 168772477
noncomputable def c2742tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333ff030300cc0fc33f000c0c30f0c0ff0
noncomputable def c2742tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c4c3103c4fccf3303cccf33fcc
noncomputable def c2742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2742tll c2742tlr
noncomputable def c2742trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fd30f40fdcfc4ff1ffc70fd
noncomputable def c2742trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3f83fecffb03efff703200f80fe
noncomputable def c2742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2742trl c2742trr
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2742t⟩
theorem c2742tll_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tll.values = true := by
  decide +kernel
theorem c2742tlr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tlr.values = true := by
  decide +kernel
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2742tll c2742tlr (by decide +kernel) c2742tll_closed c2742tlr_closed
theorem c2742trl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742trl.values = true := by
  decide +kernel
theorem c2742trr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742trr.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2742trl c2742trr (by decide +kernel) c2742trl_closed c2742trr_closed
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 171972477
noncomputable def c2743tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3333ccccfc0ff000c0c300fc3ff0
noncomputable def c2743tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f13f33fccc0c43f1
noncomputable def c2743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2743tll c2743tlr
noncomputable def c2743trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc32c0f8c3efff70320ff73fd3ff4c32
noncomputable def c2743trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033ffbffe300c3fec3f8cfef3fb3fe
noncomputable def c2743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2743trl c2743trr
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2743t⟩
theorem c2743tll_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tll.values = true := by
  decide +kernel
theorem c2743tlr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tlr.values = true := by
  decide +kernel
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2743tll c2743tlr (by decide +kernel) c2743tll_closed c2743tlr_closed
theorem c2743trl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743trl.values = true := by
  decide +kernel
theorem c2743trr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743trr.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2743trl c2743trr (by decide +kernel) c2743trl_closed c2743trr_closed
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 181572477
noncomputable def c2744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c0c3033c03f0
noncomputable def c2744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7fccc0c73cc3333ccc0f30fcc
noncomputable def c2744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2744tll c2744tlr
noncomputable def c2744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c2744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fefff7032c0fb0fe
noncomputable def c2744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2744trl c2744trr
noncomputable def c2744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2744tl c2744tr
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2744t⟩
theorem c2744tll_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tll.values = true := by
  decide +kernel
theorem c2744tlr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tlr.values = true := by
  decide +kernel
theorem c2744tl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2744tll c2744tlr (by decide +kernel) c2744tll_closed c2744tlr_closed
theorem c2744trl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744trl.values = true := by
  decide +kernel
theorem c2744trr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744trr.values = true := by
  decide +kernel
theorem c2744tr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2744trl c2744trr (by decide +kernel) c2744trl_closed c2744trr_closed
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2744tl c2744tr (by decide +kernel) c2744tl_closed c2744tr_closed
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 184772477
noncomputable def c2745tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccffc0c0cf0333f000c0c300fc0ff0
noncomputable def c2745tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7fcc0f333cc3f33031
noncomputable def c2745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2745tll c2745tlr
noncomputable def c2745trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c2745trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fefff7032c0fb0fe
noncomputable def c2745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2745trl c2745trr
noncomputable def c2745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2745tl c2745tr
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2745t⟩
theorem c2745tll_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tll.values = true := by
  decide +kernel
theorem c2745tlr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tlr.values = true := by
  decide +kernel
theorem c2745tl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2745tll c2745tlr (by decide +kernel) c2745tll_closed c2745tlr_closed
theorem c2745trl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745trl.values = true := by
  decide +kernel
theorem c2745trr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745trr.values = true := by
  decide +kernel
theorem c2745tr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2745trl c2745trr (by decide +kernel) c2745trl_closed c2745trr_closed
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2745tl c2745tr (by decide +kernel) c2745tl_closed c2745tr_closed
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 191172477
noncomputable def c2746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c0c3033c33f0
noncomputable def c2746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1ff330310f333cc3f300f1
noncomputable def c2746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2746tll c2746tlr
noncomputable def c2746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbffdc0cb03e0ff73fdc0f40fdc3f4ffd
noncomputable def c2746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0ccc30ffb3fe300fcc3
noncomputable def c2746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2746trl c2746trr
noncomputable def c2746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2746tl c2746tr
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2746t⟩
theorem c2746tll_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tll.values = true := by
  decide +kernel
theorem c2746tlr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tlr.values = true := by
  decide +kernel
theorem c2746tl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2746tll c2746tlr (by decide +kernel) c2746tll_closed c2746tlr_closed
theorem c2746trl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746trl.values = true := by
  decide +kernel
theorem c2746trr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746trr.values = true := by
  decide +kernel
theorem c2746tr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2746trl c2746trr (by decide +kernel) c2746trl_closed c2746trr_closed
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2746tl c2746tr (by decide +kernel) c2746tl_closed c2746tr_closed
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 133580477
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ccc00c0c303033ccc
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f032c0380fdcfc4ff1ffc70fd
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 136780477
noncomputable def c2748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c2748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f032c0380fdcfc4ff1ffc70fd
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2748t⟩
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  decide +kernel
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 139980477
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4ccc00c0c303033ccc
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f032c03b0fd3fc7ff103f4032
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 143180477
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0cb00e000c0fdcfc4ff1ffc70fd
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 149580477
noncomputable def c2751tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2818c7d0000ac631f40002d9f3a4c000afb3e930002b1f3a4c51f60031f40002818fa4c000ac63e930002800050c00000000600e82800018051f6000e930002d98fa4c
noncomputable def c2751tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3e7328151d0000e65400031f328151d00000a040000003281000167cca04058d9f67d00162c7ce990058b1f67d0000afb31f40002b1f67d0000b67d9f40058d9f3a64
noncomputable def c2751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764987344) c2751tll c2751tlr
noncomputable def c2751trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a018c63e0168c6318f8fba000060e2a8e063e7b40550000382016800318f8aa38073da1000af9e62a400059f39950001663e6540003ecf9950154c7cf274002becf9c5
noncomputable def c2751trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c68fb3ed38aa380004030169663ed38b1a598fb4e0168fb3ed38b1a018fb4e0168c63ed3805a59f663e0168fb318f805a31f663e0168063ed38b1a318fb4e
noncomputable def c2751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24253089342) c2751trl c2751trr
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51968405) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x167d98fb59f363e6fb3ecc7b18f031efb32cc6318c031800300018000), (unpackWindows 7 3 5 0xa3ec05880aa51d0551c0028000), c2751t⟩
theorem c2751tll_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tll.values = true := by
  decide +kernel
theorem c2751tlr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tlr.values = true := by
  decide +kernel
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764987344) c2751tll c2751tlr (by decide +kernel) c2751tll_closed c2751tlr_closed
theorem c2751trl_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751trl.values = true := by
  decide +kernel
theorem c2751trr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751trr.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24253089342) c2751trl c2751trr (by decide +kernel) c2751trl_closed c2751trr_closed
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51968405) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 152780477
noncomputable def c2752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf330c0c3333cf000c0c30f0c3ff0
noncomputable def c2752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c7c31ff3303130c4f31
noncomputable def c2752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2752tll c2752tlr
noncomputable def c2752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300f0cecf3b0323ff7ffdc0383fd33f7cfd03f73f13fc7ff1c3f73fd
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2752t⟩
theorem c2752tll_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tll.values = true := by
  decide +kernel
theorem c2752tlr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tlr.values = true := by
  decide +kernel
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2752tll c2752tlr (by decide +kernel) c2752tll_closed c2752tlr_closed
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tr.values = true := by
  decide +kernel
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 155980477
noncomputable def c2753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13333ccc00c0c303033031
noncomputable def c2753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0cb00e300f032ffc40fdc3f4c32
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2753t⟩
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tl.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tr.values = true := by
  decide +kernel
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 159180477
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4ccc00c0c303033ccc
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f00e300f0fd3fc7ff103f7032
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 165580477
noncomputable def c2755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ccc00c0c303033ccc
noncomputable def c2755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f032c0f80fdcfc4ff1ffc70fd
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2755t⟩
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tl.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tr.values = true := by
  decide +kernel
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 168780477
noncomputable def c2756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c703130c70f13f30cccf333c3000c0c303033fcc
noncomputable def c2756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c03c0fbffdc0cb0fecff7cfd0ff70fd30f40fd33f4ffd
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2756t⟩
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tl.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tr.values = true := by
  decide +kernel
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 171980477
noncomputable def c2757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4ccc00c0c303033ccc
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330cb03e300f0fd3fc7ff103f7032
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2757t⟩
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tl.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 175180477
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ccc00c0c303033ccc
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f032c0f80fdcfc4ff1ffc70fd
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 181580477
noncomputable def c2759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f1ff33ccc3f330313030ff0ffc0cf000c0c30f3c0ccc
noncomputable def c2759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c03c0fbffdc0cb0fecff70fd0ff7ff1cfc4ff103f4ffd
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2759t⟩
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tl.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tr.values = true := by
  decide +kernel
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 184780477
noncomputable def c2760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c703103c70f1f030ccc00c0c303033ccc
noncomputable def c2760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3f7032c0fbff10fc73f13fc40fd
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2760t⟩
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  decide +kernel
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 191180477
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c703103c70f1f030ccc00c0c303033ccc
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f032c0f8c03c0f40fdcfc4ff1ffc70fd
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 1410388477
noncomputable def c2762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4c0c00c0c30c033031
noncomputable def c2762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333cff2c0c83f2cfcbff2
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2762t⟩
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tl.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tr.values = true := by
  decide +kernel
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 2690388477
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb03d03f70fdc0c40f100c0c3030330f1
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300fc0f333cff2f3c83f2cfcbff2
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 5250388477
noncomputable def c2764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f403100c0c303033031
noncomputable def c2764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300f00f333fff20fcb3f23fc8003
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2764t⟩
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tl.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tr.values = true := by
  decide +kernel
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 7810388477
noncomputable def c2765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40fd3c3303103c4c0c0c3000c00c0c30c03330c
noncomputable def c2765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff2300cc0fc3c83f200cb03203cb3f2
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2765t⟩
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tl.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tr.values = true := by
  decide +kernel
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 11650388477
noncomputable def c2766tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b372ccb34008de732cd0023601cb340acd8072cd002372ccb34008de659cc802372ce7320002800050c00000000600e8280001800236396732008de739cc8
noncomputable def c2766tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1583965fb400466597ed015839537440566654dd100103965fb40046654dc100112ccb745474000379551d00000a040000003281001039537040046732dd1
noncomputable def c2766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742466464976) c2766tll c2766tlr
noncomputable def c2766trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1995205c0550e54a1f2a8e000100c0004a904030001995100c0004b2fba200019cbee88055000038200112ce5fb400467397ed2a8e01bee88002cb2fbb2
noncomputable def c2766trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cb32a5f00019cca97c00be73993f2a8e01ca97c0004b32a5f002f99664fc05be65993f51ee000e4fc00b8e5993f016e39664fc00bcb3993f
noncomputable def c2766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749291051) c2766trl c2766trr
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23192770541) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce659ce6591cb3995072a6732966401c80018000), (unpackWindows 7 3 5 0x2b005528e80010551c0028000), c2766t⟩
theorem c2766tll_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tll.values = true := by
  decide +kernel
theorem c2766tlr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tlr.values = true := by
  decide +kernel
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742466464976) c2766tll c2766tlr (by decide +kernel) c2766tll_closed c2766tlr_closed
theorem c2766trl_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766trl.values = true := by
  decide +kernel
theorem c2766trr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766trr.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749291051) c2766trl c2766trr (by decide +kernel) c2766trl_closed c2766trr_closed
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23192770541) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 14210388477
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c7c0c00c0c303033031
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fcff2c0c83f2cfcbff2
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 18050388477
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f703100c0c3030300f1
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc03cfc8ff2ffcbc03
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 24450388477
noncomputable def c2769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f2c3f43fdcff40f1c3c4c0c00c0c30c0c40fd
noncomputable def c2769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffcf0cfc33fc8c030f0ccff
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2769t⟩
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tl.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tr.values = true := by
  decide +kernel
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 130396477
noncomputable def c2770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc03c3f70320f0c0f1c3c4c0c00c0c30c0c40fd
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2770t⟩
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  decide +kernel
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 1730292477
noncomputable def c2771tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d5e800854c557a0461ea2d5e81187a8557a0021530002e1f050c0000000060000061f0180000a000143000281187a8
noncomputable def c2771tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c3e05400000032810000f80ca0555600089e02aad87c2d5156b61f0b54b5ad87c2d52d5600089e0
noncomputable def c2771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22919711572) c2771tll c2771tlr
noncomputable def c2771trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2bd50000da255aa8c3e1d6d6aa30f87501540000e0abd50008c6d2aaa044fac556a8113eb1b5aa044fac4aaaa30f875
noncomputable def c2771trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb5aa04618fcaaa811863f55aa04618fcaa380004032aac8c3eb0956b230fac2b5ac8c3eb0baad8000403
noncomputable def c2771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22853778114) c2771trl c2771trr
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817049629) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x118c3e08c3c0040000), (unpackWindows 12 3 5 0xb57aaaf6d6b2ad62aad6b5556a9555af5402a80028000), c2771t⟩
theorem c2771tll_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tll.values = true := by
  decide +kernel
theorem c2771tlr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tlr.values = true := by
  decide +kernel
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22919711572) c2771tll c2771tlr (by decide +kernel) c2771tll_closed c2771tlr_closed
theorem c2771trl_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771trl.values = true := by
  decide +kernel
theorem c2771trr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771trr.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22853778114) c2771trl c2771trr (by decide +kernel) c2771trl_closed c2771trr_closed
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817049629) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 3010292477
noncomputable def c2772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1303c7330ccc030330c300c43330cccc33030000c0303000cc0300c
noncomputable def c2772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc03f330f303c8ccf2cc00c0ccd3333400cd333c4c00d30334c032
noncomputable def c2772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2772tl c2772tr
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2772t⟩
theorem c2772tl_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tl.values = true := by
  decide +kernel
theorem c2772tr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tr.values = true := by
  decide +kernel
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2772tl c2772tr (by decide +kernel) c2772tl_closed c2772tr_closed
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 4290292477
noncomputable def c2773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c2773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f0cf03030ccc33f0c
noncomputable def c2773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2773tll c2773tlr
noncomputable def c2773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd333730d003700d0c340cd
noncomputable def c2773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ccc3303cc03ccc80f2c3c8f03
noncomputable def c2773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2773trl c2773trr
noncomputable def c2773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2773tl c2773tr
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2773t⟩
theorem c2773tll_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tll.values = true := by
  decide +kernel
theorem c2773tlr_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tlr.values = true := by
  decide +kernel
theorem c2773tl_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2773tll c2773tlr (by decide +kernel) c2773tll_closed c2773tlr_closed
theorem c2773trl_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773trl.values = true := by
  decide +kernel
theorem c2773trr_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773trr.values = true := by
  decide +kernel
theorem c2773tr_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2773trl c2773trr (by decide +kernel) c2773trl_closed c2773trr_closed
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2773tl c2773tr (by decide +kernel) c2773tl_closed c2773tr_closed
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 5570292477
noncomputable def c2774tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0ccc0f30fcc3c3000c303030c0330
noncomputable def c2774tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3330c3c33c0c3fc3ff0303030c
noncomputable def c2774tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15600) c2774tlll c2774tllr
noncomputable def c2774tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc4331c0c4c31f0c7331
noncomputable def c2774tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d033700d33c7cf1003430d
noncomputable def c2774tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2774tlrl c2774tlrr
noncomputable def c2774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2774tll c2774tlr
noncomputable def c2774trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb032ccc8fcdf3343cdcf37fcd
noncomputable def c2774trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f0030fcb3f2000cc03
noncomputable def c2774trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2774trll c2774trlr
noncomputable def c2774trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03f3c3c30ccc30f0cfc3
noncomputable def c2774trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfcc3cf0f033cccf
noncomputable def c2774trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c2774trrl c2774trrr
noncomputable def c2774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2774trl c2774trr
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2774t⟩
theorem c2774tlll_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tlll.values = true := by
  decide +kernel
theorem c2774tllr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tllr.values = true := by
  decide +kernel
theorem c2774tll_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15600) c2774tlll c2774tllr (by decide +kernel) c2774tlll_closed c2774tllr_closed
theorem c2774tlrl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tlrl.values = true := by
  decide +kernel
theorem c2774tlrr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tlrr.values = true := by
  decide +kernel
theorem c2774tlr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2774tlrl c2774tlrr (by decide +kernel) c2774tlrl_closed c2774tlrr_closed
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2774tll c2774tlr (by decide +kernel) c2774tll_closed c2774tlr_closed
theorem c2774trll_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trll.values = true := by
  decide +kernel
theorem c2774trlr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trlr.values = true := by
  decide +kernel
theorem c2774trl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2774trll c2774trlr (by decide +kernel) c2774trll_closed c2774trlr_closed
theorem c2774trrl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trrl.values = true := by
  decide +kernel
theorem c2774trrr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trrr.values = true := by
  decide +kernel
theorem c2774trr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c2774trrl c2774trrr (by decide +kernel) c2774trrl_closed c2774trrr_closed
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2774trl c2774trr (by decide +kernel) c2774trl_closed c2774trr_closed
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2775M : Machine 4 := unpackMachine4 8130292477
noncomputable def c2775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c2775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fc300f1c3c730c3033c0c0c30f0c
noncomputable def c2775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2775tll c2775tlr
noncomputable def c2775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c334ccdf33730d003700d0c340cd
noncomputable def c2775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3c0ccc3303f0f20ccb33203c8c03
noncomputable def c2775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2775trl c2775trr
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2775t⟩
theorem c2775tll_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tll.values = true := by
  decide +kernel
theorem c2775tlr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tlr.values = true := by
  decide +kernel
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2775tll c2775tlr (by decide +kernel) c2775tll_closed c2775tlr_closed
theorem c2775trl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775trl.values = true := by
  decide +kernel
theorem c2775trr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775trr.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2775trl c2775trr (by decide +kernel) c2775trl_closed c2775trr_closed
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 9410292477
noncomputable def c2776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c2776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f0cf03030ccc33f0c
noncomputable def c2776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2776tll c2776tlr
noncomputable def c2776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd333730d003700d0c340cd
noncomputable def c2776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ccc3303cc03ccc80f2c3c8f03
noncomputable def c2776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2776trl c2776trr
noncomputable def c2776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2776tl c2776tr
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2776t⟩
theorem c2776tll_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tll.values = true := by
  decide +kernel
theorem c2776tlr_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tlr.values = true := by
  decide +kernel
theorem c2776tl_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2776tll c2776tlr (by decide +kernel) c2776tll_closed c2776tlr_closed
theorem c2776trl_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776trl.values = true := by
  decide +kernel
theorem c2776trr_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776trr.values = true := by
  decide +kernel
theorem c2776tr_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2776trl c2776trr (by decide +kernel) c2776trl_closed c2776trr_closed
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2776tl c2776tr (by decide +kernel) c2776tl_closed c2776tr_closed
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 11970292477
noncomputable def c2777tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c2777tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c400d03c70f133c703130c7f0ccc30f0c00c7c31
noncomputable def c2777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2777tll c2777tlr
noncomputable def c2777trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f334032c0c80cdc33430d3037c0dcc34ccd
noncomputable def c2777trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ccc3003f00f300fc03c3c8003c00cf03
noncomputable def c2777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2777trl c2777trr
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2777t⟩
theorem c2777tll_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tll.values = true := by
  decide +kernel
theorem c2777tlr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tlr.values = true := by
  decide +kernel
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2777tll c2777tlr (by decide +kernel) c2777tll_closed c2777tlr_closed
theorem c2777trl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777trl.values = true := by
  decide +kernel
theorem c2777trr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777trr.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2777trl c2777trr (by decide +kernel) c2777trl_closed c2777trr_closed
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 14530292477
noncomputable def c2778tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33000cc3033030cc0f030000c03030cc0c3f030
noncomputable def c2778tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030c0c030f00c00c30f0f0cccc0f330fccc0fcf0
noncomputable def c2778tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13104) c2778tlll c2778tllr
noncomputable def c2778tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0c03c330f0c33c30f30cf0c30330cccc33f30c
noncomputable def c2778tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf10f3c73cf13f3c4ccf1c03c40cf1c33c7ccf1
noncomputable def c2778tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2778tlrl c2778tlrr
noncomputable def c2778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2778tll c2778tlr
noncomputable def c2778trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd0c33730cd3c334c0cdf003400cdc0337c0cd
noncomputable def c2778trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cd3f337fccd0cf343ccdc3334cccdf33373ccd
noncomputable def c2778trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2778trll c2778trlr
noncomputable def c2778trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf2033cb0cf2333c8c0f2f00c800f2c03cbc0f2
noncomputable def c2778trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff333f0c3ff303fc0fcb30030c0fc333f
noncomputable def c2778trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2778trrl c2778trrr
noncomputable def c2778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2778trl c2778trr
noncomputable def c2778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2778tl c2778tr
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2778t⟩
theorem c2778tlll_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlll.values = true := by
  decide +kernel
theorem c2778tllr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tllr.values = true := by
  decide +kernel
theorem c2778tll_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13104) c2778tlll c2778tllr (by decide +kernel) c2778tlll_closed c2778tllr_closed
theorem c2778tlrl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlrl.values = true := by
  decide +kernel
theorem c2778tlrr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlrr.values = true := by
  decide +kernel
theorem c2778tlr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2778tlrl c2778tlrr (by decide +kernel) c2778tlrl_closed c2778tlrr_closed
theorem c2778tl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2778tll c2778tlr (by decide +kernel) c2778tll_closed c2778tlr_closed
theorem c2778trll_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trll.values = true := by
  decide +kernel
theorem c2778trlr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trlr.values = true := by
  decide +kernel
theorem c2778trl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2778trll c2778trlr (by decide +kernel) c2778trll_closed c2778trlr_closed
theorem c2778trrl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trrl.values = true := by
  decide +kernel
theorem c2778trrr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trrr.values = true := by
  decide +kernel
theorem c2778trr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2778trrl c2778trrr (by decide +kernel) c2778trrl_closed c2778trrr_closed
theorem c2778tr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2778trl c2778trr (by decide +kernel) c2778trl_closed c2778trr_closed
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2778tl c2778tr (by decide +kernel) c2778tl_closed c2778tr_closed
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 15810292477
noncomputable def c2779tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc00330c0cc0f030000c03030cc0c3f030
noncomputable def c2779tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c33f00c00c33f3300ccc333303ccc0300c
noncomputable def c2779tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246576) c2779tlll c2779tllr
noncomputable def c2779tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c43cf1cf3c4ccf1033c70cf1f33c700f13c0c400f13cc33c30c0cc33330cfcc30f0f1
noncomputable def c2779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2779tll c2779tlr
noncomputable def c2779trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf337cccd0f3370ccdfc3340ccd3333730cdf033430cdc0334c00df003400cd30334f0cd
noncomputable def c2779trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccff303f0ccff3003333cbccf20c0fc0cf2303cbc0f2003cbfccd300cbc032c03cb0cf2
noncomputable def c2779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2779trl c2779trr
noncomputable def c2779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2779tl c2779tr
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2779t⟩
theorem c2779tlll_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tlll.values = true := by
  decide +kernel
theorem c2779tllr_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tllr.values = true := by
  decide +kernel
theorem c2779tll_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246576) c2779tlll c2779tllr (by decide +kernel) c2779tlll_closed c2779tllr_closed
theorem c2779tlr_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tlr.values = true := by
  decide +kernel
theorem c2779tl_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2779tll c2779tlr (by decide +kernel) c2779tll_closed c2779tlr_closed
theorem c2779trl_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779trl.values = true := by
  decide +kernel
theorem c2779trr_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779trr.values = true := by
  decide +kernel
theorem c2779tr_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2779trl c2779trr (by decide +kernel) c2779trl_closed c2779trr_closed
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2779tl c2779tr (by decide +kernel) c2779tl_closed c2779tr_closed
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 17090292477
noncomputable def c2780tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c2780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d003700d30370f133c7f0ccc30f0c03c7cf1
noncomputable def c2780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2780tll c2780tlr
noncomputable def c2780trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccbf32c0cbc320cc8ccdf3340cd3c37f0dc334032
noncomputable def c2780trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff30cc3ff0fcf03fc0cc03c3cbcf2f00ccc3
noncomputable def c2780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2780trl c2780trr
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2780t⟩
theorem c2780tll_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tll.values = true := by
  decide +kernel
theorem c2780tlr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tlr.values = true := by
  decide +kernel
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2780tll c2780tlr (by decide +kernel) c2780tll_closed c2780tlr_closed
theorem c2780trl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780trl.values = true := by
  decide +kernel
theorem c2780trr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780trr.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2780trl c2780trr (by decide +kernel) c2780trl_closed c2780trr_closed
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 18370292477
noncomputable def c2781tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c2781tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d3034cf1f3c400dfc300f10c3330c3c330f1
noncomputable def c2781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2781tll c2781tlr
noncomputable def c2781trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320cc8ccdf334032fc340cd0c3730d3c370cd
noncomputable def c2781trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc3f30cc3ff00cf0303cb0f2300ff03
noncomputable def c2781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2781trl c2781trr
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2781t⟩
theorem c2781tll_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tll.values = true := by
  decide +kernel
theorem c2781tlr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tlr.values = true := by
  decide +kernel
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2781tll c2781tlr (by decide +kernel) c2781tll_closed c2781tlr_closed
theorem c2781trl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781trl.values = true := by
  decide +kernel
theorem c2781trr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781trr.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2781trl c2781trr (by decide +kernel) c2781trl_closed c2781trr_closed
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 22210292477
noncomputable def c2782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c2782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f0cf03030ccc33f0c
noncomputable def c2782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2782tll c2782tlr
noncomputable def c2782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd333730d003700d0c340cd
noncomputable def c2782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfccc330fcc03ccc80f2c3c8f03
noncomputable def c2782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2782trl c2782trr
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2782t⟩
theorem c2782tll_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tll.values = true := by
  decide +kernel
theorem c2782tlr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tlr.values = true := by
  decide +kernel
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2782tll c2782tlr (by decide +kernel) c2782tll_closed c2782tlr_closed
theorem c2782trl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782trl.values = true := by
  decide +kernel
theorem c2782trr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782trr.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2782trl c2782trr (by decide +kernel) c2782trl_closed c2782trr_closed
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 24770292477
noncomputable def c2783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03300c3033ff0f3c0ff00033f30ccc0f30f0c0030c0c0c300cc0cf0
noncomputable def c2783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330dc03430df3c70f133c400dfcc73313cc7f0ccc30f0c0cc40f1
noncomputable def c2783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2783tll c2783tlr
noncomputable def c2783trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80f2c3c833200cb032ccc8fcd0f373cd3337f0d03370cdf337fcd
noncomputable def c2783trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fff3ffc3fcf3f03fccffff0f3c33f0ccc3300cf030f0cc3f
noncomputable def c2783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2783trl c2783trr
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2783t⟩
theorem c2783tll_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tll.values = true := by
  decide +kernel
theorem c2783tlr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tlr.values = true := by
  decide +kernel
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2783tll c2783tlr (by decide +kernel) c2783tll_closed c2783tlr_closed
theorem c2783trl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783trl.values = true := by
  decide +kernel
theorem c2783trr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783trr.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2783trl c2783trr (by decide +kernel) c2783trl_closed c2783trr_closed
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 456708477
noncomputable def c2784tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x340031030c400f10ccc0300c000c030300f0c03c0c
noncomputable def c2784tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3230c3400cd033343c0d0c0340c0d33034030d
noncomputable def c2784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2784tll c2784tlr
noncomputable def c2784trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c000e0c00f30030f0c803320c0c80c32330c8c332
noncomputable def c2784trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc30c30f30c30f30f3303cf00cfc030cc0cf303
noncomputable def c2784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c2784trl c2784trr
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c2784t⟩
theorem c2784tll_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784tll.values = true := by
  decide +kernel
theorem c2784tlr_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784tlr.values = true := by
  decide +kernel
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2784tll c2784tlr (by decide +kernel) c2784tll_closed c2784tlr_closed
theorem c2784trl_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784trl.values = true := by
  decide +kernel
theorem c2784trr_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784trr.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c2784trl c2784trr (by decide +kernel) c2784trl_closed c2784trr_closed
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 469508477
noncomputable def c2785t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c30320003b300330034300d000c0300c003c4c032
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2785t⟩
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785t.values = true := by
  decide +kernel
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 479108477
noncomputable def c2786tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d000c400f100034300c000c030300f0c03c0c
noncomputable def c2786tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c800cd000c8030d03034cc0d0f034c30d
noncomputable def c2786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2786tll c2786tlr
noncomputable def c2786trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330030003800030c00c0332030c8cc320f0c8c332
noncomputable def c2786trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30cf3030c30c33030f00f3c033f00f3303
noncomputable def c2786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c2786trl c2786trr
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2786t⟩
theorem c2786tll_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tll.values = true := by
  decide +kernel
theorem c2786tlr_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tlr.values = true := by
  decide +kernel
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2786tll c2786tlr (by decide +kernel) c2786tll_closed c2786tlr_closed
theorem c2786trl_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786trl.values = true := by
  decide +kernel
theorem c2786trr_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786trr.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c2786trl c2786trr (by decide +kernel) c2786trl_closed c2786trr_closed
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 488708477
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd3037c0d0034cf1f3c700d03c4c31f0c4c0c00c3c30f0330f1
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc033cf833eccfbf3e30f803ec0f8c3200cb032f0cbc3e
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 501508477
noncomputable def c2788tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd0c33000f100fc4300c000c000f00c3c03c0c
noncomputable def c2788tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03233c3403cd000c83c0d0c0340c0d330340f0d
noncomputable def c2788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2788tll c2788tlr
noncomputable def c2788trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003000f8c03e330f80f32030c8cc320f0c8cf32
noncomputable def c2788trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3cfc0cff030cf0cfc033c00c3c03cf00c3f03
noncomputable def c2788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c2788trl c2788trr
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c2788t⟩
theorem c2788tll_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tll.values = true := by
  decide +kernel
theorem c2788tlr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tlr.values = true := by
  decide +kernel
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2788tll c2788tlr (by decide +kernel) c2788tll_closed c2788tlr_closed
theorem c2788trl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788trl.values = true := by
  decide +kernel
theorem c2788trr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788trr.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c2788trl c2788trr (by decide +kernel) c2788trl_closed c2788trr_closed
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 504708477
noncomputable def c2789t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c3032000fb300330034300d000c0300c003c4c032
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2789t⟩
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789t.values = true := by
  decide +kernel
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 511108477
noncomputable def c2790tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d003c4000d300343c0c000c030f00c0300331
noncomputable def c2790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c80032300c8cf0d330343c0d03c3403cd
noncomputable def c2790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c2790tll c2790tlr
noncomputable def c2790trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00c3003cc00ccf32330c83c3203cc8003e
noncomputable def c2790trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0c00c30cf0f3f03cf00cfc030fc0cff03
noncomputable def c2790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c2790trl c2790trr
noncomputable def c2790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c2790tl c2790tr
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c2790t⟩
theorem c2790tll_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790tll.values = true := by
  decide +kernel
theorem c2790tlr_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790tlr.values = true := by
  decide +kernel
theorem c2790tl_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c2790tll c2790tlr (by decide +kernel) c2790tll_closed c2790tlr_closed
theorem c2790trl_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790trl.values = true := by
  decide +kernel
theorem c2790trr_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790trr.values = true := by
  decide +kernel
theorem c2790tr_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c2790trl c2790trr (by decide +kernel) c2790trl_closed c2790trr_closed
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c2790tl c2790tr (by decide +kernel) c2790tl_closed c2790tr_closed
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 450316477
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c3003cc00cc032003340ccd0000c000d030c400f10c03000300c0c03330000c4c00d
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 2) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 453572477
noncomputable def c2792tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c2792tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cf30fccff33ccc30300cc33303cc
noncomputable def c2792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c2792tll c2792tlr
noncomputable def c2792trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc0f43fdcff7ff10fc73f13fc403d
noncomputable def c2792trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3383cecf3b00e00cb03200380ce
noncomputable def c2792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2792trl c2792trr
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2792t⟩
theorem c2792tll_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tll.values = true := by
  decide +kernel
theorem c2792tlr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tlr.values = true := by
  decide +kernel
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c2792tll c2792tlr (by decide +kernel) c2792tll_closed c2792tlr_closed
theorem c2792trl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792trl.values = true := by
  decide +kernel
theorem c2792trr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792trr.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2792trl c2792trr (by decide +kernel) c2792trl_closed c2792trr_closed
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 456772477
noncomputable def c2793tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c0c3003c0cf0
noncomputable def c2793tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13f33fcc00c43cc3030cccf3333cc
noncomputable def c2793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2793tll c2793tlr
noncomputable def c2793trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f40fdc3f7ff10fc73f13fc403d
noncomputable def c2793trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3383cecf3b00e3ff7ffdc0c80ce
noncomputable def c2793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2793trl c2793trr
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2793t⟩
theorem c2793tll_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tll.values = true := by
  decide +kernel
theorem c2793tlr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tlr.values = true := by
  decide +kernel
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2793tll c2793tlr (by decide +kernel) c2793tll_closed c2793tlr_closed
theorem c2793trl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793trl.values = true := by
  decide +kernel
theorem c2793trr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793trr.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2793trl c2793trr (by decide +kernel) c2793trl_closed c2793trr_closed
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 459972477
noncomputable def c2794tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c2794tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc3333ccc0f30fcc
noncomputable def c2794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2794tll c2794tlr
noncomputable def c2794trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff403dcfc4ff1ffc703d
noncomputable def c2794trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3cecf380cec0c800ec03b0ce
noncomputable def c2794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2794trl c2794trr
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2794t⟩
theorem c2794tll_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tll.values = true := by
  decide +kernel
theorem c2794tlr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tlr.values = true := by
  decide +kernel
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2794tll c2794tlr (by decide +kernel) c2794tll_closed c2794tlr_closed
theorem c2794trl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794trl.values = true := by
  decide +kernel
theorem c2794trr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794trr.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2794trl c2794trr (by decide +kernel) c2794trl_closed c2794trr_closed
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 469572477
noncomputable def c2795tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4300c0cf303fcc0c3c003f0000c033300fcc00ff0
noncomputable def c2795tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300333338c3ce33f38c032300f40cfd00ff4c0ce
noncomputable def c2795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2795tl c2795tr
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2795t⟩
theorem c2795tl_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tl.values = true := by
  decide +kernel
theorem c2795tr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tr.values = true := by
  decide +kernel
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2795tl c2795tr (by decide +kernel) c2795tl_closed c2795tr_closed
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 472772477
noncomputable def c2796tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c2796tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc7c310cc73313f33fccf3303cccf30c31
noncomputable def c2796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2796tll c2796tlr
noncomputable def c2796trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f403dc0f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c2796trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0ce0f3b3cec0cb00ecff4ffdfff40ce
noncomputable def c2796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2796trl c2796trr
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2796t⟩
theorem c2796tll_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tll.values = true := by
  decide +kernel
theorem c2796tlr_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tlr.values = true := by
  decide +kernel
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2796tll c2796tlr (by decide +kernel) c2796tll_closed c2796tlr_closed
theorem c2796trl_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796trl.values = true := by
  decide +kernel
theorem c2796trr_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796trr.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2796trl c2796trr (by decide +kernel) c2796trl_closed c2796trr_closed
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 475972477
noncomputable def c2797tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330300c0f0303cf0000c000f00c3c00ff0
noncomputable def c2797tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf403f103fc43fcc033303ccc0cf3000f1
noncomputable def c2797tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c2797tlll c2797tllr
noncomputable def c2797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc8cc320f0c83032000c8c032030c83f3d0ccf4cf3d0f0f4303d030f4cc3d30cf403fd
noncomputable def c2797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2797tll c2797tlr
noncomputable def c2797trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c38cc0e00c38c00e33cc83f32000380c0e
noncomputable def c2797trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00c3003cc00cc3ce33c38c0ce33338cfce
noncomputable def c2797trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c2797trll c2797trlr
noncomputable def c2797trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff0cf3c3cff0cfcc33c30f3cc3ccf0cff030fc0f3f03ccc0f3c033f00c33033cc0f30c3
noncomputable def c2797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c2797trl c2797trr
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2797t⟩
theorem c2797tlll_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tlll.values = true := by
  decide +kernel
theorem c2797tllr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tllr.values = true := by
  decide +kernel
theorem c2797tll_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c2797tlll c2797tllr (by decide +kernel) c2797tlll_closed c2797tllr_closed
theorem c2797tlr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tlr.values = true := by
  decide +kernel
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2797tll c2797tlr (by decide +kernel) c2797tll_closed c2797tlr_closed
theorem c2797trll_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797trll.values = true := by
  decide +kernel
theorem c2797trlr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797trlr.values = true := by
  decide +kernel
theorem c2797trl_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c2797trll c2797trlr (by decide +kernel) c2797trll_closed c2797trlr_closed
theorem c2797trr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797trr.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c2797trl c2797trr (by decide +kernel) c2797trl_closed c2797trr_closed
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 479172477
noncomputable def c2798tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cc0ff303c0c0c3303ccc0f3c00ff0000c000f00c3c0300c
noncomputable def c2798tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c33d33cf403fd300f40c3d00fc40ff1000f4cc3d
noncomputable def c2798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2798tll c2798tlr
noncomputable def c2798trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfce0c00cc0ce33338c3ce33038c30e30cc8cf3230038cf0e
noncomputable def c2798trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f30c3cf30f33c3ccc0c3f030f00f3c030cc0f3f03
noncomputable def c2798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c2798trl c2798trr
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2798t⟩
theorem c2798tll_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tll.values = true := by
  decide +kernel
theorem c2798tlr_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tlr.values = true := by
  decide +kernel
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2798tll c2798tlr (by decide +kernel) c2798tll_closed c2798tlr_closed
theorem c2798trl_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798trl.values = true := by
  decide +kernel
theorem c2798trr_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798trr.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c2798trl c2798trr (by decide +kernel) c2798trl_closed c2798trr_closed
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 485572477
noncomputable def c2799tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c0c3003c0cf0
noncomputable def c2799tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc3030cccf3333cc
noncomputable def c2799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2799tll c2799tlr
noncomputable def c2799trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff403dcfc4ff1ffc703d
noncomputable def c2799trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fefff7032c0fb0fe
noncomputable def c2799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2799trl c2799trr
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2799t⟩
theorem c2799tll_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tll.values = true := by
  decide +kernel
theorem c2799tlr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tlr.values = true := by
  decide +kernel
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2799tll c2799tlr (by decide +kernel) c2799tll_closed c2799tlr_closed
theorem c2799trl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799trl.values = true := by
  decide +kernel
theorem c2799trr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799trr.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2799trl c2799trr (by decide +kernel) c2799trl_closed c2799trr_closed
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 488772477
noncomputable def c2800tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c2800tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4fccff30c31f3303cc03330cc33333cc
noncomputable def c2800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2800tll c2800tlr
noncomputable def c2800trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d33f7cfdffc403d0fc73f13fc703d
noncomputable def c2800trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0fe0ffb3fe00fb03e3ff7ffdc0c80fe
noncomputable def c2800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2800trl c2800trr
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2800t⟩
theorem c2800tll_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tll.values = true := by
  decide +kernel
theorem c2800tlr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tlr.values = true := by
  decide +kernel
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2800tll c2800tlr (by decide +kernel) c2800tll_closed c2800tlr_closed
theorem c2800trl_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800trl.values = true := by
  decide +kernel
theorem c2800trr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800trr.values = true := by
  decide +kernel
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2800trl c2800trr (by decide +kernel) c2800trl_closed c2800trr_closed
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 491972477
noncomputable def c2801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cc3fc3ff03033cf00fc30f000c00f033c33f0
noncomputable def c2801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f13f33fccf3303cccf300f1
noncomputable def c2801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2801tll c2801tlr
noncomputable def c2801trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ec0c8c32f0cb3fd3ff7c3dc0f4c3d0ff7ffd
noncomputable def c2801trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c2801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2801trl c2801trr
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2801t⟩
theorem c2801tll_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tll.values = true := by
  decide +kernel
theorem c2801tlr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tlr.values = true := by
  decide +kernel
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2801tll c2801tlr (by decide +kernel) c2801tll_closed c2801tlr_closed
theorem c2801trl_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801trl.values = true := by
  decide +kernel
theorem c2801trr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801trr.values = true := by
  decide +kernel
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2801trl c2801trr (by decide +kernel) c2801trl_closed c2801trr_closed
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 501572477
noncomputable def c2802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c2802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff303cc3030cccf3333cc
noncomputable def c2802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2802tll c2802tlr
noncomputable def c2802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff703d0ff7ff10fc73f13fc403d
noncomputable def c2802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fefff7032c0fb0fe
noncomputable def c2802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2802trl c2802trr
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2802t⟩
theorem c2802tll_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tll.values = true := by
  decide +kernel
theorem c2802tlr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tlr.values = true := by
  decide +kernel
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2802tll c2802tlr (by decide +kernel) c2802tll_closed c2802tlr_closed
theorem c2802trl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trl.values = true := by
  decide +kernel
theorem c2802trr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trr.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2802trl c2802trr (by decide +kernel) c2802trl_closed c2802trr_closed
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 504772477
noncomputable def c2803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c2803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43ccf030cccf3333cc
noncomputable def c2803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2803tll c2803tlr
noncomputable def c2803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd00f703d0ff4ff1f3c43f1cfc7ff1
noncomputable def c2803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fefff7032c0fb0fe
noncomputable def c2803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2803trl c2803trr
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2803t⟩
theorem c2803tll_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tll.values = true := by
  decide +kernel
theorem c2803tlr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tlr.values = true := by
  decide +kernel
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2803tll c2803tlr (by decide +kernel) c2803tll_closed c2803tlr_closed
theorem c2803trl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803trl.values = true := by
  decide +kernel
theorem c2803trr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803trr.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2803trl c2803trr (by decide +kernel) c2803trl_closed c2803trr_closed
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 511172477
noncomputable def c2804tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f4033d00fc43fcc003c40ff10f330300c0c3300cf0000c030f003fc033cc
noncomputable def c2804tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c3fc30c30ccffecc00c3cc3333f8cf3e303f8c03e00ff4c03230cf8c3fe
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2804t⟩
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804tl.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804tr.values = true := by
  decide +kernel
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 2) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 450380477
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032300fcf100f703d03c70f100c0c0cf030cf1
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 1730388477
noncomputable def c2806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3c4cf1f3c7c0c00c303030300f1
noncomputable def c2806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303ccf2c0c80f2c3cbcf2
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2806t⟩
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tl.values = true := by
  decide +kernel
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tr.values = true := by
  decide +kernel
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 3010388477
noncomputable def c2807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f2c0f40fdc3f40f1c3c4c0c00c0c30c0c403d
noncomputable def c2807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc03303fc0fcfc8ff233cbcf20fcbff2
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2807t⟩
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tl.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tr.values = true := by
  decide +kernel
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 4290388477
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c03c0c803dc0f40f100c0c0cc3c40f2
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 8130388477
noncomputable def c2809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303f0f2c0c80f233cb03dc3c403d3030030003300c03c4032
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2809t⟩
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  decide +kernel
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 11970388477
noncomputable def c2810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f2330c8c332003f4cc3d30cf4c032003c43c0c000c43c30000c030300c030c03d
noncomputable def c2810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf00c3cf30f0f03c300f3c03cfc0fcc30f3c03ccc0f300300fc800030300c000f
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2810t⟩
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810tl.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810tr.values = true := by
  decide +kernel
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 24770388477
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032003c4c03d03ff4300c000c033f00ffc00f31
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00ffc33ff03ffcf03f03fcb300303f0c30ff
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 450396477
noncomputable def c2812tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c030033103cc433f0000c030f00f3c03ff0
noncomputable def c2812tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c30c30330cc03200cf403fd03ff73003
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2812t⟩
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812tl.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812tr.values = true := by
  decide +kernel
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 520708477
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80cdc33703200c40f100c0c3030330f1
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c38c03330c30e3cc800ec03b30e
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 520716477
noncomputable def c2814tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc70331cffc0300cc00c433f0ccfc030f0000c03030cc3c03ff0
noncomputable def c2814tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd03f3700cd00f3703cd003c700f103cc70f3133cc400cd
noncomputable def c2814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c2814tll c2814tlr
noncomputable def c2814trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03b30030303b0c0e33038cc320f0c80c3233f34c032c30c8c00e
noncomputable def c2814trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f033fc0f0f0333c0c3f03ccc0cf303c0c0cc3030cc0c0f03
noncomputable def c2814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c2814trl c2814trr
noncomputable def c2814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c2814tl c2814tr
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xccc00), c2814t⟩
theorem c2814tll_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tll.values = true := by
  decide +kernel
theorem c2814tlr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tlr.values = true := by
  decide +kernel
theorem c2814tl_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c2814tll c2814tlr (by decide +kernel) c2814tll_closed c2814tlr_closed
theorem c2814trl_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814trl.values = true := by
  decide +kernel
theorem c2814trr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814trr.values = true := by
  decide +kernel
theorem c2814tr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c2814trl c2814trr (by decide +kernel) c2814trl_closed c2814trr_closed
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c2814tl c2814tr (by decide +kernel) c2814tl_closed c2814tr_closed
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 520772477
noncomputable def c2815tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c2815tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fccf3303cccf33fcc
noncomputable def c2815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2815tll c2815tlr
noncomputable def c2815trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff403dcfc4ff1ffc40fd
noncomputable def c2815trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3cecf380cec0c800ec03b0ce
noncomputable def c2815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2815trl c2815trr
noncomputable def c2815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2815tl c2815tr
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2815t⟩
theorem c2815tll_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815tll.values = true := by
  decide +kernel
theorem c2815tlr_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815tlr.values = true := by
  decide +kernel
theorem c2815tl_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2815tll c2815tlr (by decide +kernel) c2815tll_closed c2815tlr_closed
theorem c2815trl_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815trl.values = true := by
  decide +kernel
theorem c2815trr_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815trr.values = true := by
  decide +kernel
theorem c2815tr_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2815trl c2815trr (by decide +kernel) c2815trl_closed c2815trr_closed
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2815tl c2815tr (by decide +kernel) c2815tl_closed c2815tr_closed
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 520780477
noncomputable def c2816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c2816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c00ec03b0fd3fc7ff103f7032
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2816t⟩
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tl.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tr.values = true := by
  decide +kernel
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 520796477
noncomputable def c2817tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303030fcc
noncomputable def c2817tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320ccb0fdcfc403d03f43fd
noncomputable def c2817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2817tll c2817tlr
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0fcc3c30ccc30f0cc03c33b3cecc3800ec03830e3c380c3
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2817t⟩
theorem c2817tll_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tll.values = true := by
  decide +kernel
theorem c2817tlr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tlr.values = true := by
  decide +kernel
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2817tll c2817tlr (by decide +kernel) c2817tll_closed c2817tlr_closed
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 533508477
noncomputable def c2818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c800f100334c0320f0c0300c000c03030030c03c0c
noncomputable def c2818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30f3c03ccc0c30c300c38c30e30cc8c00e3303b3003
noncomputable def c2818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2818tl c2818tr
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2818t⟩
theorem c2818tl_closed : every (GhostNGram.checkLocal c2818M c2818S 2) c2818tl.values = true := by
  decide +kernel
theorem c2818tr_closed : every (GhostNGram.checkLocal c2818M c2818S 2) c2818tr.values = true := by
  decide +kernel
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 2) c2818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2818tl c2818tr (by decide +kernel) c2818tl_closed c2818tr_closed
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 533516477
noncomputable def c2819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c800cd300c80c320c0303c0c000c030300f0c000f1
noncomputable def c2819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30c03030cc0f330330c3b3003300380c0e3303b3c03
noncomputable def c2819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c2819tl c2819tr
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2819t⟩
theorem c2819tl_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819tl.values = true := by
  decide +kernel
theorem c2819tr_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819tr.values = true := by
  decide +kernel
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c2819tl c2819tr (by decide +kernel) c2819tl_closed c2819tr_closed
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 533572477
noncomputable def c2820t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300330338ccce300c800fd033f4c00e003c4300c0cf303330000c0303000fc00ff1
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2820t⟩
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820t.values = true := by
  decide +kernel
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 533580477
noncomputable def c2821t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00c00fd300c8c00e0c33000f1000c030300c03003f1
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2821t⟩
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821t.values = true := by
  decide +kernel
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 533596477
noncomputable def c2822tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3203cc800f1003f4c0320f0c0300c000c03030030c03c0c
noncomputable def c2822tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0f3f0300f0c33c333c3b300330038cc0e03c3b3c03
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c2822t⟩
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822tl.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822tr.values = true := by
  decide +kernel
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 536772477
noncomputable def c2823tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c33333f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c2823tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33313cc4c31f0c4331ff300310f333cc3f33031
noncomputable def c2823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2823tll c2823tlr
noncomputable def c2823trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c2823trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0ce0f3b3ce003b00e3ff7ffdc0c80ce
noncomputable def c2823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2823trl c2823trr
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2823t⟩
theorem c2823tll_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tll.values = true := by
  decide +kernel
theorem c2823tlr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tlr.values = true := by
  decide +kernel
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2823tll c2823tlr (by decide +kernel) c2823tll_closed c2823tlr_closed
theorem c2823trl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823trl.values = true := by
  decide +kernel
theorem c2823trr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823trr.values = true := by
  decide +kernel
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2823trl c2823trr (by decide +kernel) c2823trl_closed c2823trr_closed
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 536780477
noncomputable def c2824tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030cccf333cf000c0c30f0c3ff0
noncomputable def c2824tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c7c3100c703130c4f31
noncomputable def c2824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2824tll c2824tlr
noncomputable def c2824trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdcfc4ff1ffc70fd
noncomputable def c2824trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0cecf3800e3ff7ffdc0cb00e
noncomputable def c2824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2824trl c2824trr
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2824t⟩
theorem c2824tll_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tll.values = true := by
  decide +kernel
theorem c2824tlr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tlr.values = true := by
  decide +kernel
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2824tll c2824tlr (by decide +kernel) c2824tll_closed c2824tlr_closed
theorem c2824trl_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824trl.values = true := by
  decide +kernel
theorem c2824trr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824trr.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2824trl c2824trr (by decide +kernel) c2824trl_closed c2824trr_closed
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 543044477
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00cc00e0000c3003000c8c032000c0300c003c4000e
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 549516477
noncomputable def c2826t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c3303030f80c32300fb30030333400f1303343330000c330300c030c032
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2826t⟩
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826t.values = true := by
  decide +kernel
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 549572477
noncomputable def c2827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc0f333ccff30cccffc0c0ccfc003030c03f03fc3ccc
noncomputable def c2827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c3fecff80fe00fb03ec3fbffdcff4ffdc3f4ff1ffc40fd0ff7032
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2827t⟩
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tl.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tr.values = true := by
  decide +kernel
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 549580477
noncomputable def c2828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4ccc00c0c303033ccc
noncomputable def c2828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0fb0fd3fc7ff103f7032
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2828t⟩
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tl.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tr.values = true := by
  decide +kernel
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 549596477
noncomputable def c2829t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0c33c303f0c0f3e03cc8c03ecc00c0ffd003c4c0fd0ffc00030cc0c033f00c030c032
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2829t⟩
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 2) c2829t.values = true := by
  decide +kernel
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 552708477
noncomputable def c2830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c3c303030c31
noncomputable def c2830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03ccf8f3efcfb03ef33703200f833e
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2830t⟩
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tl.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tr.values = true := by
  decide +kernel
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 552772477
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c43cccf300cc00c3c3030330cc
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f03e03fb032c3c4c3d33f403e
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 552780477
noncomputable def c2832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303330c31
noncomputable def c2832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c03c0fb03200fb0fe3ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2832t⟩
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  decide +kernel
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 552788477
noncomputable def c2833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe300f03ec0c803e0ff80f1c3c4c0c00c3c3030c4cfd
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2833t⟩
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  decide +kernel
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 565452477
noncomputable def c2834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c2834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300ffcdc0c803e0f373cdcfc4ff1ffc4fcd
noncomputable def c2834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2834tl c2834tr
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2834t⟩
theorem c2834tl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tl.values = true := by
  decide +kernel
theorem c2834tr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tr.values = true := by
  decide +kernel
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2834tl c2834tr (by decide +kernel) c2834tl_closed c2834tr_closed
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 565460477
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc40313333ccc03c4cf0f3c00f000c0c30c3c0c0c
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300f0323f37fcd00fb0cd0f3400d3fc7ff103373cd
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 565468477
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7fcc03c7ccc3030ccc3f30ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc030ffb3fe03f803ec0fb0feff373cd3f37ff1cfc4ff10f37032
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 565500477
noncomputable def c2837t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fb300300f340fcd300c8300c03cc433f0000c030f00ffc000f1
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2837t⟩
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 2) c2837t.values = true := by
  decide +kernel
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 565508477
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430cc0f3303cf0000c030f0033c0300c
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0ccf3ecc00cc03e00f34c03203cc80f3e
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 2) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 2) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 2) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 565516477
noncomputable def c2839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf34c0320f33000f100fc4300c0f03030f0000c000f00f3c030cc
noncomputable def c2839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f33c3cf00c0f030fc0ccc3e33cf8c03e330c8cf32030fb3003
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2839t⟩
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 2) c2839tl.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 2) c2839tr.values = true := by
  decide +kernel
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 2) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 565532477
noncomputable def c2840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4cccf3300f133c3cf000c00f0c3c0c0c
noncomputable def c2840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f03200fb03ecff4ffd3fc7ff10ff7ffd
noncomputable def c2840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2840tl c2840tr
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2840t⟩
theorem c2840tl_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tl.values = true := by
  decide +kernel
theorem c2840tr_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tr.values = true := by
  decide +kernel
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2840tl c2840tr (by decide +kernel) c2840tl_closed c2840tr_closed
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 565540477
noncomputable def c2841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc7c313333ccc03c4cf0f3c00f000c3c30c3c0c0c
noncomputable def c2841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300f0323ff7ffd00fbcfd0ff7c3d3fc7ff133f73fd
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2841t⟩
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tl.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tr.values = true := by
  decide +kernel
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 565548477
noncomputable def c2842tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c2842tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ff300f1c3c73cc3333ccc0f30fcc
noncomputable def c2842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2842tll c2842tlr
noncomputable def c2842trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303efff703200fb3fd3fc7ff10ff4ffd
noncomputable def c2842trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cffefff83fec3f8cfef3fb3fe
noncomputable def c2842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2842trl c2842trr
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2842t⟩
theorem c2842tll_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tll.values = true := by
  decide +kernel
theorem c2842tlr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tlr.values = true := by
  decide +kernel
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2842tll c2842tlr (by decide +kernel) c2842tll_closed c2842tlr_closed
theorem c2842trl_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842trl.values = true := by
  decide +kernel
theorem c2842trr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842trr.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2842trl c2842trr (by decide +kernel) c2842trl_closed c2842trr_closed
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 565572477
noncomputable def c2843tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c2843tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff303cc3030cccf3333cc
noncomputable def c2843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2843tll c2843tlr
noncomputable def c2843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c3fecff80fe00fb03ec3fbffdcff4ffdffc43f1cfc4ff10ff7032
noncomputable def c2843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2843tl c2843tr
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2843t⟩
theorem c2843tll_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tll.values = true := by
  decide +kernel
theorem c2843tlr_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tlr.values = true := by
  decide +kernel
theorem c2843tl_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2843tll c2843tlr (by decide +kernel) c2843tll_closed c2843tlr_closed
theorem c2843tr_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tr.values = true := by
  decide +kernel
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2843tl c2843tr (by decide +kernel) c2843tl_closed c2843tr_closed
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 565580477
noncomputable def c2844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f30cccf333fccffc3cf03fc30f000c00f033c0c0c
noncomputable def c2844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe300f03ec0c803ec3fb3fd3ff7ff1cfc4ff10ff7ffd
noncomputable def c2844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2844tl c2844tr
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2844t⟩
theorem c2844tl_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tl.values = true := by
  decide +kernel
theorem c2844tr_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tr.values = true := by
  decide +kernel
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2844tl c2844tr (by decide +kernel) c2844tl_closed c2844tr_closed
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 565596477
noncomputable def c2845tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c3303ccc003c43cf0000c030f0033c0300c
noncomputable def c2845tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3cc00c33c303f0c0f3e300c80f32300f8cf3e
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2845t⟩
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tl.values = true := by
  decide +kernel
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tr.values = true := by
  decide +kernel
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 568644477
noncomputable def c2846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300fcf1c0c803e03c70f100c0c0cf030cf1
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2846t⟩
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  decide +kernel
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 575044477
noncomputable def c2847t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc30f30c033ecc00c30c3300c80332000c0300c003c4c03e
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2847t⟩
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847t.values = true := by
  decide +kernel
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 3138292477
noncomputable def c2848tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030ccc030030cfccc333303ccc0300cf0cc3033030cc33030000c0303000cc03330
noncomputable def c2848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1333c7ccf1033c700f1303c70cf1300c7f30cc00c7330cf0c30330c3cc3000f1
noncomputable def c2848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2848tll c2848tlr
noncomputable def c2848trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0323f337fccd0f334cccdf33373ccd03334c0cdf033400cd3f3c7fcf1c03370ccd
noncomputable def c2848trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03cc00ff003f300ff33cb0cf2333cbc0f2c03c8c0f2033cb3003
noncomputable def c2848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2848trl c2848trr
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2848t⟩
theorem c2848tll_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tll.values = true := by
  decide +kernel
theorem c2848tlr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tlr.values = true := by
  decide +kernel
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2848tll c2848tlr (by decide +kernel) c2848tll_closed c2848tlr_closed
theorem c2848trl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848trl.values = true := by
  decide +kernel
theorem c2848trr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848trr.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2848trl c2848trr (by decide +kernel) c2848trl_closed c2848trr_closed
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 3138308477
noncomputable def c2849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80cdc33703200c40f100c0c3030330f1
noncomputable def c2849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc03c30fcc3fcc33cc8c03330c00f
noncomputable def c2849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2849tl c2849tr
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2849t⟩
theorem c2849tl_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tl.values = true := by
  decide +kernel
theorem c2849tr_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tr.values = true := by
  decide +kernel
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2849tl c2849tr (by decide +kernel) c2849tl_closed c2849tr_closed
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 3138316477
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa9000375d00203755d74aa90000ba100203762ec400855d8bb1042e01bab8010bbaaeae00000000060152b8000180000a00014300000003281
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aaec43015401bb12c0003b0c8170154002247c0028dd862b0001842100c0003b0840301540000e08aa380004030000842100c00055d8403
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2237486941) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x157606ec55d51baaeab80373b08c21084200018000), (unpackWindows 5 3 5 0x1552002002a80028000), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2237486941) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 3138388477
noncomputable def c2851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0cb0f1c0f40fd00c703100c0c3030300f1
noncomputable def c2851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c00fc03fc0f3fcbff2f3c83f2cfc8c03
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2851t⟩
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tl.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tr.values = true := by
  decide +kernel
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 3138396477
noncomputable def c2852tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa900037dd002037d5f74aa90000ba1002037e2ec400855f8bb1042e01beb8010bbeafae00000000060152b8000180000a00014300000003281
noncomputable def c2852tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3eafc43015401bf12c0003f0c8170154002247c0028df862b0001842100c0003f0840301540000e08aa380004030000842100c00055f8403
noncomputable def c2852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2237618141) c2852tl c2852tr
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x157e06fc55f51beafabc037bf08c21084200018000), (unpackWindows 5 3 5 0x1552002002a80028000), c2852t⟩
theorem c2852tl_closed : every (GhostNGram.checkLocal c2852M c2852S 2) c2852tl.values = true := by
  decide +kernel
theorem c2852tr_closed : every (GhostNGram.checkLocal c2852M c2852S 2) c2852tr.values = true := by
  decide +kernel
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 2) c2852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2237618141) c2852tl c2852tr (by decide +kernel) c2852tl_closed c2852tr_closed
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 8258292477
noncomputable def c2853tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c2853tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fc300f1c3c730c3033c0c0c30f0c
noncomputable def c2853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2853tll c2853tlr
noncomputable def c2853trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c8332cccbccd03370cd3334032
noncomputable def c2853trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f303c30fcc3c00f300cf03330f00f
noncomputable def c2853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2853trl c2853trr
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2853t⟩
theorem c2853tll_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tll.values = true := by
  decide +kernel
theorem c2853tlr_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tlr.values = true := by
  decide +kernel
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2853tll c2853tlr (by decide +kernel) c2853tll_closed c2853tlr_closed
theorem c2853trl_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853trl.values = true := by
  decide +kernel
theorem c2853trr_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853trr.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2853trl c2853trr (by decide +kernel) c2853trl_closed c2853trr_closed
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 8258308477
noncomputable def c2854tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c800f100334c0320f0c0300c000c03030030c03c0c
noncomputable def c2854tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3cc00f3303c030fccc0c30c330ccb3003cf00f30c3
noncomputable def c2854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2854tl c2854tr
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2854t⟩
theorem c2854tl_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tl.values = true := by
  decide +kernel
theorem c2854tr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tr.values = true := by
  decide +kernel
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2854tl c2854tr (by decide +kernel) c2854tl_closed c2854tr_closed
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 8258316477
noncomputable def c2855tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf0c000c00c303030c300c
noncomputable def c2855tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00c80cdc3c4cf1f3c70cd
noncomputable def c2855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2855tll c2855tlr
noncomputable def c2855trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f00c303cc0f003cccb0f2000cc03
noncomputable def c2855trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc0f330c00fc03fc0f
noncomputable def c2855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c2855trl c2855trr
noncomputable def c2855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2855tl c2855tr
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2855t⟩
theorem c2855tll_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tll.values = true := by
  decide +kernel
theorem c2855tlr_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tlr.values = true := by
  decide +kernel
theorem c2855tl_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2855tll c2855tlr (by decide +kernel) c2855tll_closed c2855tlr_closed
theorem c2855trl_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855trl.values = true := by
  decide +kernel
theorem c2855trr_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855trr.values = true := by
  decide +kernel
theorem c2855tr_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c2855trl c2855trr (by decide +kernel) c2855trl_closed c2855trr_closed
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2855tl c2855tr (by decide +kernel) c2855tl_closed c2855tr_closed
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 8258388477
noncomputable def c2856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc800f1003f4300c000c0303000030030c
noncomputable def c2856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cc00f0c03f3003003c803f20c00c000f
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2856t⟩
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856tl.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856tr.values = true := by
  decide +kernel
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2857M : Machine 4 := unpackMachine4 8258396477
noncomputable def c2857tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c3cc0330ccc0c3000c3030f0c3f30
noncomputable def c2857tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc80f2c0cbcfd00c8332c3f7cf103f70f1fc300f133c4cfd
noncomputable def c2857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2857tll c2857tlr
noncomputable def c2857trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3330cf03fc0c3c30c0cc03f00c0030fcb3f2c00f303
noncomputable def c2857trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cffc3cccfcf3c30fcc3cc0f003f00ff03cf0f
noncomputable def c2857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c2857trl c2857trr
noncomputable def c2857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2857tl c2857tr
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2857t⟩
theorem c2857tll_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tll.values = true := by
  decide +kernel
theorem c2857tlr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tlr.values = true := by
  decide +kernel
theorem c2857tl_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2857tll c2857tlr (by decide +kernel) c2857tll_closed c2857tlr_closed
theorem c2857trl_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857trl.values = true := by
  decide +kernel
theorem c2857trr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857trr.values = true := by
  decide +kernel
theorem c2857tr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c2857trl c2857trr (by decide +kernel) c2857trl_closed c2857trr_closed
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2857tl c2857tr (by decide +kernel) c2857tl_closed c2857tr_closed
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 9538292477
noncomputable def c2858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030f30fcc0c0cf0c033000c303030c3330
noncomputable def c2858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4031cc30f0cfc33031
noncomputable def c2858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2858tll c2858tlr
noncomputable def c2858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbccdc0cb33203370cdf3c400dc034ccd
noncomputable def c2858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f303c30fcc3c00f300cf03330f00f
noncomputable def c2858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2858trl c2858trr
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2858t⟩
theorem c2858tll_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tll.values = true := by
  decide +kernel
theorem c2858tlr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tlr.values = true := by
  decide +kernel
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2858tll c2858tlr (by decide +kernel) c2858tll_closed c2858tlr_closed
theorem c2858trl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858trl.values = true := by
  decide +kernel
theorem c2858trr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858trr.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2858trl c2858trr (by decide +kernel) c2858trl_closed c2858trr_closed
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 10837444477
noncomputable def c2859t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f30033c00cc00f300c83032000c0300c003c4000e
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2859t⟩
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859t.values = true := by
  decide +kernel
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 10872644477
noncomputable def c2860t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f30033c00cc00f300c83032000c0300c003c4003e
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2860t⟩
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860t.values = true := by
  decide +kernel
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 14658292477
noncomputable def c2861tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c330303c0c30330
noncomputable def c2861tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c30030cc0c30300cfccc0f0f03f3c0f00c
noncomputable def c2861tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c2861tlll c2861tllr
noncomputable def c2861tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c330f0c33c33f30c0cc33330c3cc300f0c
noncomputable def c2861tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c43cf1cf3c4ccf1c03c40cf1c33c7ccf1
noncomputable def c2861tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2861tlrl c2861tlrr
noncomputable def c2861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c2861tll c2861tlr
noncomputable def c2861trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33370ccd3333730cd30337c0cd0c3340ccd
noncomputable def c2861trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c8c032f00c833cdcf334fccdff33733cd
noncomputable def c2861trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2861trll c2861trlr
noncomputable def c2861trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcbccf200fcb0cf2303cbc0f2033c8ccf2
noncomputable def c2861trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff333f0c3ff303f300ffc03f0c0fc333f
noncomputable def c2861trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c2861trrl c2861trrr
noncomputable def c2861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c2861trl c2861trr
noncomputable def c2861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2861tl c2861tr
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2861t⟩
theorem c2861tlll_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tlll.values = true := by
  decide +kernel
theorem c2861tllr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tllr.values = true := by
  decide +kernel
theorem c2861tll_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c2861tlll c2861tllr (by decide +kernel) c2861tlll_closed c2861tllr_closed
theorem c2861tlrl_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tlrl.values = true := by
  decide +kernel
theorem c2861tlrr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tlrr.values = true := by
  decide +kernel
theorem c2861tlr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2861tlrl c2861tlrr (by decide +kernel) c2861tlrl_closed c2861tlrr_closed
theorem c2861tl_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c2861tll c2861tlr (by decide +kernel) c2861tll_closed c2861tlr_closed
theorem c2861trll_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trll.values = true := by
  decide +kernel
theorem c2861trlr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trlr.values = true := by
  decide +kernel
theorem c2861trl_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2861trll c2861trlr (by decide +kernel) c2861trll_closed c2861trlr_closed
theorem c2861trrl_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trrl.values = true := by
  decide +kernel
theorem c2861trrr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trrr.values = true := by
  decide +kernel
theorem c2861trr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c2861trrl c2861trrr (by decide +kernel) c2861trrl_closed c2861trrr_closed
theorem c2861tr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c2861trl c2861trr (by decide +kernel) c2861trl_closed c2861trr_closed
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2861tl c2861tr (by decide +kernel) c2861tl_closed c2861tr_closed
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 14658388477
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f7c0c00c0c3030300f1
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33fcc03cfc8ff2ffc803f
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 14658396477
noncomputable def c2863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c80ffd33ff4c0fd0f03000f1333f73ff0ccfc03ff0cfcc00030cc0c33c300cfc0300c
noncomputable def c2863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfccc3f03cff3fc303f0c3fc3300fc33c303c0f3f030300ccf320000f3003cf00f33c3
noncomputable def c2863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c2863tl c2863tr
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2863t⟩
theorem c2863tl_closed : every (GhostNGram.checkLocal c2863M c2863S 2) c2863tl.values = true := by
  decide +kernel
theorem c2863tr_closed : every (GhostNGram.checkLocal c2863M c2863S 2) c2863tr.values = true := by
  decide +kernel
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 2) c2863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c2863tl c2863tr (by decide +kernel) c2863tl_closed c2863tr_closed
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 15938292477
noncomputable def c2864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f0c30c7c310c3330c00c3c303030f0c
noncomputable def c2864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300c03fc0fc0f23337ccdc0cb0f2
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2864t⟩
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tl.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tr.values = true := by
  decide +kernel
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 15938316477
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c3c303030c31
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfc03ff337032300f03f
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 15938396477
noncomputable def c2866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc03fc0c8c03c0fc0f1c3c4c0c00c3c3030c4cfd
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2866t⟩
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  decide +kernel
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 21058260477
noncomputable def c2867t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00cc03f0033403cd300c80031003c430f0000c030300c030000d
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2867t⟩
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867t.values = true := by
  decide +kernel
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 21058300477
noncomputable def c2868t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00cc03f00f340fcd300c8300c03cc433f0000c030f00ffc000f1
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2868t⟩
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 2) c2868t.values = true := by
  decide +kernel
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 21058316477
noncomputable def c2869tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc803cd300c8cc320c0303c0c000c030f00f3c000f1
noncomputable def c2869tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3fccf0cc03f330fc0f03cc00c0c03cf00f3f03
noncomputable def c2869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c2869tl c2869tr
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2869t⟩
theorem c2869tl_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869tl.values = true := by
  decide +kernel
theorem c2869tr_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869tr.values = true := by
  decide +kernel
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c2869tl c2869tr (by decide +kernel) c2869tl_closed c2869tr_closed
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 21058340477
noncomputable def c2870t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f300cb3003fc3f430fd3c3f403fd3c0f7f031003c430f0000c3f0300c033f03d
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c2870t⟩
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 2) c2870t.values = true := by
  decide +kernel
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 21058396477
noncomputable def c2871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf320000c03fd300c8cc320c0303c0c000c030f00f3c000f1
noncomputable def c2871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cff3fc3300fccc3fcfc0f33c30300f3c0303c0c0fc3
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2871t⟩
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 2) c2871tl.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 2) c2871tr.values = true := by
  decide +kernel
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 2) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 22338244477
noncomputable def c2872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ffcf1c0c8c0303c70f100c0c0cf030cf1
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2872t⟩
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  decide +kernel
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 757468477
noncomputable def c2873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc3333cccff33ff0cfc0ff0f3c0030f0c0cf00fc0c0c
noncomputable def c2873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb032c0fb0fe3f343cdcf34ccd3fc7ff1f337fcd
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2873t⟩
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tl.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tr.values = true := by
  decide +kernel
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 1986292477
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c730c3c33f0c3033c0c00c3030f0c030c
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb0f230cfccd33c7cf13337032
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 3266292477
noncomputable def c2875tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc030030cfccc333303ccc0300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c2875tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c700f1303c70cf1300c4f30cfcc30330c30c33c30cccc3000f1
noncomputable def c2875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c2875tll c2875tlr
noncomputable def c2875trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf334fccdf33370ccd333343ccdcc337c0cd0c337fcf1cf3c4fcf1303340ccd
noncomputable def c2875trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03fccf2cc0cf300fc33cbc0f2033cb00f2300c800f2303c8ccf2
noncomputable def c2875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c2875trl c2875trr
noncomputable def c2875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c2875tl c2875tr
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2875t⟩
theorem c2875tll_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875tll.values = true := by
  decide +kernel
theorem c2875tlr_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875tlr.values = true := by
  decide +kernel
theorem c2875tl_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c2875tll c2875tlr (by decide +kernel) c2875tll_closed c2875tlr_closed
theorem c2875trl_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875trl.values = true := by
  decide +kernel
theorem c2875trr_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875trr.values = true := by
  decide +kernel
theorem c2875tr_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c2875trl c2875trr (by decide +kernel) c2875trl_closed c2875trr_closed
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c2875tl c2875tr (by decide +kernel) c2875tl_closed c2875tr_closed
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 4546292477
noncomputable def c2876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f333703203cb30c03c4c0c00c3c300c330f1
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2876t⟩
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  decide +kernel
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 5826292477
noncomputable def c2877tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030ccc030030cfccc333303ccc0300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c2877tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c4fcf1f33c70cf1333c43cf1c03c7f30c003c7330cf0c30330c3cc300cf1
noncomputable def c2877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2877tll c2877tlr
noncomputable def c2877trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c800f23f3343ccdcf337fccd333340ccdc333430cd30337c0cdcc337cccd
noncomputable def c2877trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03cc0f3333cf300f300ccccf2f33c80cf2303cbc0f2c33cb3033
noncomputable def c2877tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c2877trl c2877trr
noncomputable def c2877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2877tl c2877tr
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2877t⟩
theorem c2877tll_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877tll.values = true := by
  decide +kernel
theorem c2877tlr_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877tlr.values = true := by
  decide +kernel
theorem c2877tl_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2877tll c2877tlr (by decide +kernel) c2877tll_closed c2877tlr_closed
theorem c2877trl_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877trl.values = true := by
  decide +kernel
theorem c2877trr_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877trr.values = true := by
  decide +kernel
theorem c2877tr_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c2877trl c2877trr (by decide +kernel) c2877trl_closed c2877trr_closed
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2877tl c2877tr (by decide +kernel) c2877tl_closed c2877tr_closed
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 8386292477
noncomputable def c2878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03c8c3300cb0f13337032cc30c0c0c3000c00c3c30c0300f1
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2878t⟩
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  decide +kernel
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 9666292477
noncomputable def c2879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f1f0c3000f1c0c33f00c00c30c30ccc030f0300c030c030000c30030f00c0f00c
noncomputable def c2879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fc03cb3033f00cb30cd300c800f2c0037f0f10003730f1f03c430f13c3c430cd
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2879t⟩
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879tl.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879tr.values = true := by
  decide +kernel
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 12226292477
noncomputable def c2880tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cc03330c0cc3fc3000cc0c330cf0c3f0300f0c33030000c030303c0c0fc30
noncomputable def c2880tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c30c0cc33030c3f030030c30c30300c3c030f0f03ccc3f3303f3c03c0c
noncomputable def c2880tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c2880tlll c2880tllr
noncomputable def c2880tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccf10f3c70cf1c03c40cf1333c4cf0cf3c300f0c3cc33f30cc3c3000f1
noncomputable def c2880tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ccd33337f0cdcc334f0cd03334c0cdf033400cd3f3c7fcf1c033430cd
noncomputable def c2880tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2880tlrl c2880tlrr
noncomputable def c2880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c2880tll c2880tlr
noncomputable def c2880trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cb00f230cc8cc32f30cbc332300c833cdccf34fccd0f3373ccdff337c032
noncomputable def c2880trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033cc0ccc033000cf0033f00cfccf200fcb0cf2f03c80cf2333cb03f2
noncomputable def c2880trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2880trll c2880trlr
noncomputable def c2880trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003c000fcc3cf3cf3c003fcc33cf0cf0c33fc0cc0c33330cf3333
noncomputable def c2880trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33c330f00c3f030fccc3fcc0f0f03f0c0fcc03c0c0f3303f3c0f
noncomputable def c2880trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c2880trrl c2880trrr
noncomputable def c2880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2880trl c2880trr
noncomputable def c2880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c2880tl c2880tr
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2880t⟩
theorem c2880tlll_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tlll.values = true := by
  decide +kernel
theorem c2880tllr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tllr.values = true := by
  decide +kernel
theorem c2880tll_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c2880tlll c2880tllr (by decide +kernel) c2880tlll_closed c2880tllr_closed
theorem c2880tlrl_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tlrl.values = true := by
  decide +kernel
theorem c2880tlrr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tlrr.values = true := by
  decide +kernel
theorem c2880tlr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2880tlrl c2880tlrr (by decide +kernel) c2880tlrl_closed c2880tlrr_closed
theorem c2880tl_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c2880tll c2880tlr (by decide +kernel) c2880tll_closed c2880tlr_closed
theorem c2880trll_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880trll.values = true := by
  decide +kernel
theorem c2880trlr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880trlr.values = true := by
  decide +kernel
theorem c2880trl_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2880trll c2880trlr (by decide +kernel) c2880trll_closed c2880trlr_closed
theorem c2880trrl_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880trrl.values = true := by
  decide +kernel
theorem c2880trrr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880trrr.values = true := by
  decide +kernel
theorem c2880trr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c2880trrl c2880trrr (by decide +kernel) c2880trrl_closed c2880trrr_closed
theorem c2880tr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2880trl c2880trr (by decide +kernel) c2880trl_closed c2880trr_closed
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c2880tl c2880tr (by decide +kernel) c2880tl_closed c2880tr_closed
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 14786292477
noncomputable def c2881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f333703203cb30c03c4c0c00c3c300c330f1
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2881t⟩
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  decide +kernel
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 16066292477
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f0cfc3030c00c3c30303330c
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0f230cf032c3c4ccdf3340f2
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 17346292477
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13c33f0c03c430c00c3c30303330c
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cc0f2f337032f0cb0f2
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 18626292477
noncomputable def c2884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0cfc3030c00c3c30303330c
noncomputable def c2884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cc0f23337ccdc0cb0f2
noncomputable def c2884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2884tl c2884tr
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2884t⟩
theorem c2884tl_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884tl.values = true := by
  decide +kernel
theorem c2884tr_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884tr.values = true := by
  decide +kernel
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2884tl c2884tr (by decide +kernel) c2884tl_closed c2884tr_closed
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 22466292477
noncomputable def c2885tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c30c30c0c030f330fccc0030c0ccc0c330f0cc00330000c0f030c0cc33330
noncomputable def c2885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf13f3c7ccf1c33c4ccf10f3c400f1c03c4f30c0cc33330cfcc300cf1
noncomputable def c2885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c2885tll c2885tlr
noncomputable def c2885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f337fccd0f334cccdf33373ccd0333430cdcc334c0cd0033700cdf03370ccd
noncomputable def c2885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333fcccfc303ff33cb3033cc0fc0cf2c33c8c0f2003cb00f2f03c8ccf2
noncomputable def c2885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2885trl c2885trr
noncomputable def c2885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2885tl c2885tr
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2885t⟩
theorem c2885tll_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885tll.values = true := by
  decide +kernel
theorem c2885tlr_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885tlr.values = true := by
  decide +kernel
theorem c2885tl_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c2885tll c2885tlr (by decide +kernel) c2885tll_closed c2885tlr_closed
theorem c2885trl_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885trl.values = true := by
  decide +kernel
theorem c2885trr_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885trr.values = true := by
  decide +kernel
theorem c2885tr_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2885trl c2885trr (by decide +kernel) c2885trl_closed c2885trr_closed
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2885tl c2885tr (by decide +kernel) c2885tl_closed c2885tr_closed
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 709508477
noncomputable def c2886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330c3b30ec0cb3f1333700ec3c4ccc03c40f000c3c3030303f1
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2886t⟩
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  decide +kernel
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 712708477
noncomputable def c2887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0320c3b30e03c70f100c3c303030ccd
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2887t⟩
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  decide +kernel
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 719108477
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303cf0320c3b30e03c70f100c3c303030ccd
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 725508477
noncomputable def c2889tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xadb49aa0078b6d26a8000a3b49aa00788ed26a855623b49aa1558800050c000a3b4943000036d2180000000006014748000180000a0001430002b6d250c
noncomputable def c2889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3da4db452aab6936d140005a4d7152a8e000ec962a38003b255562db494d0000000328101e23b494d15588ed253401e2db494d00005a43281
noncomputable def c2889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466923034280) c2889tll c2889tlr
noncomputable def c2889trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b150076aca015526dab2800049b691e015401dab28f150076aca015401da478f15007691e01540000e0ab150000382000126b8e0ab15007691e
noncomputable def c2889trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaaada4d8db8aab693636c003da4d8bb2aaa000e36e2aa80038dbac5526da558aa38000483ac5526dab2805549b69563c5526da55a2a38000483
noncomputable def c2889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036506589898) c2889trl c2889trr
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382325144389) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x126d803b36d21da569340018000), (unpackWindows 12 3 5 0x8aaa555555880f1ac5478a805545472a8e001c0028000), c2889t⟩
theorem c2889tll_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tll.values = true := by
  decide +kernel
theorem c2889tlr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tlr.values = true := by
  decide +kernel
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466923034280) c2889tll c2889tlr (by decide +kernel) c2889tll_closed c2889tlr_closed
theorem c2889trl_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889trl.values = true := by
  decide +kernel
theorem c2889trr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889trr.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036506589898) c2889trl c2889trr (by decide +kernel) c2889trl_closed c2889trr_closed
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382325144389) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 731908477
noncomputable def c2890tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b8e318e001ef58e2b20adb80038e001ee01c638007b8e38ac8000000006014748000180000a000143007bc638ac8
noncomputable def c2890tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d631c5d015a01c71740038e31c5d000f18c7174000000328101ef58c638007be2b18e001ef1c56380aa38003c25
noncomputable def c2890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33225382112) c2890tll c2890tlr
noncomputable def c2890trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x563891e00011c49c58055007891e000118e24780004712382000f1c57174055000038200018938e080005712382
noncomputable def c2890trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e2b8bcb000e38e2f2c003c638bcb000f58e2f2c003c712bbb000a3c49aa80028e389362a8e000120c0568078bcb
noncomputable def c2890tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103516446) c2890trl c2890trr
noncomputable def c2890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1043012701) c2890tl c2890tr
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x315c56388c7038e003c47158e258ac6b18c6311c6201c40018000), (unpackWindows 6 3 5 0x5680aa2a8e001c0028000), c2890t⟩
theorem c2890tll_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tll.values = true := by
  decide +kernel
theorem c2890tlr_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tlr.values = true := by
  decide +kernel
theorem c2890tl_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33225382112) c2890tll c2890tlr (by decide +kernel) c2890tll_closed c2890tlr_closed
theorem c2890trl_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890trl.values = true := by
  decide +kernel
theorem c2890trr_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890trr.values = true := by
  decide +kernel
theorem c2890tr_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103516446) c2890trl c2890trr (by decide +kernel) c2890trl_closed c2890trr_closed
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1043012701) c2890tl c2890tr (by decide +kernel) c2890tl_closed c2890tr_closed
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 741508477
noncomputable def c2891tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c2891tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf3370f13f33fcc03c40cd
noncomputable def c2891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2891tll c2891tlr
noncomputable def c2891trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e3ccbf32c0f83323f37fcdc0cb332
noncomputable def c2891trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c2891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2891trl c2891trr
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2891t⟩
theorem c2891tll_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tll.values = true := by
  decide +kernel
theorem c2891tlr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tlr.values = true := by
  decide +kernel
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2891tll c2891tlr (by decide +kernel) c2891tll_closed c2891tlr_closed
theorem c2891trl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891trl.values = true := by
  decide +kernel
theorem c2891trr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891trr.values = true := by
  decide +kernel
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2891trl c2891trr (by decide +kernel) c2891trl_closed c2891trr_closed
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 744708477
noncomputable def c2892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccf3efcf833ef337032ccfbcf1c3c4cf1f030030f0c0c0c03c4ccd
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2892t⟩
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  decide +kernel
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 751108477
noncomputable def c2893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333ccf3e0cfb33efcfbccdc3c4ccdf030030f0c0c0c03c7032
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2893t⟩
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  decide +kernel
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 757508477
noncomputable def c2894tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf00c0333cf0333c03cf03f3c0f0f0fc3c030f0000c0f030cc3c00cf0
noncomputable def c2894tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f10c33403f1ff33000f10cfc43ccccf3300ccc3c333f0cc33330fccc
noncomputable def c2894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c2894tll c2894tlr
noncomputable def c2894trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03e00cfb3f3203cc83f32300f8f3cdfcf3433cd00f34c3cdccf34c032
noncomputable def c2894trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f33cfcfff3ecfcf8ff3ecc0cccf3ef3cf80f3e30cfbc33ec3cf83f3e
noncomputable def c2894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c2894trl c2894trr
noncomputable def c2894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c2894tl c2894tr
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 6 3 2 0xfcfcc3300), c2894t⟩
theorem c2894tll_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tll.values = true := by
  decide +kernel
theorem c2894tlr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tlr.values = true := by
  decide +kernel
theorem c2894tl_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c2894tll c2894tlr (by decide +kernel) c2894tll_closed c2894tlr_closed
theorem c2894trl_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894trl.values = true := by
  decide +kernel
theorem c2894trr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894trr.values = true := by
  decide +kernel
theorem c2894tr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c2894trl c2894trr (by decide +kernel) c2894trl_closed c2894trr_closed
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c2894tl c2894tr (by decide +kernel) c2894tl_closed c2894tr_closed
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 3266316477
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f03230cc30f03c70f100c3c303030ccd
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 4546316477
noncomputable def c2896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f03c8c33303f0f13334c0c00c3c3003c7032
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2896t⟩
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  decide +kernel
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 5826316477
noncomputable def c2897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3f03230cc0f303c70f100c3c303030ccd
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2897t⟩
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  decide +kernel
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 8386316477
noncomputable def c2898tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x14935c54004b6318d0001318c63400000003281000a3a49aa0004d24d8b8000000006014748000180000a0001430004c9b18d0
noncomputable def c2898tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55007491f000126b920c0003634483000118d120c0550000382000126c68940003631a25000118c6894aa38000483
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083979301) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe83a4a318b631936349340018000), (unpackWindows 4 3 5 0x154551c0028000), c2898t⟩
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898tl.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898tr.values = true := by
  decide +kernel
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083979301) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 16066316477
noncomputable def c2899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfcc33f3370320cffcf1c3c4cf1f030030f0c0c0c03c4ccd
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2899t⟩
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  decide +kernel
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 17346316477
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccdc0c80f100c3c3030330f1
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3ff3c8c33f0cc33f
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 18626316477
noncomputable def c2901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcf330cccf30cffccdc3c4ccdf030030f0c0c0c03c7032
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2901t⟩
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  decide +kernel
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 21186316477
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x149b5c54004b6318d0001318c63400000003281000a3a4daa0004d26d8b8000000006014748000180000a0001430004cdb18d0
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55007499f000136b920c0003634483000118d120c0550000382000136c68940003631a25000118c6894aa38000483
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083979301) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe83a4e318b6319b6349b40018000), (unpackWindows 4 3 5 0x154551c0028000), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083979301) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 22466316477
noncomputable def c2903tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0fcf0ff3c033f03c3c3f0f0000c0f0300c3c03cf0
noncomputable def c2903tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43f0c3fc33ff0c0cc30f30c3ffc3fff00c033f30c
noncomputable def c2903tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2903tlll c2903tllr
noncomputable def c2903tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccdf333430cdcc3340ccdff3c4c0cd0f3c73cf13f3c7c0cd
noncomputable def c2903tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3433cdccf34f3cd00f34c3cdcf334fccdff337c3cd
noncomputable def c2903tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2903tlrl c2903tlrr
noncomputable def c2903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2903tll c2903tlr
noncomputable def c2903trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf2f33c8c032303cbc0f2cff34ffcd33f37cfcd0ff37ffcd
noncomputable def c2903trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf33333cccff333cc0cc0333f0fc8cff2f3fc83333
noncomputable def c2903trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2903trll c2903trlr
noncomputable def c2903trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccffc33f0ccff333fcc0fc033fcfcccff33ffcccc33f
noncomputable def c2903trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff30ffcf3ff33ffcfcfcff3f33cffcf3f0fcffff3f
noncomputable def c2903trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3903) c2903trrl c2903trrr
noncomputable def c2903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c2903trl c2903trr
noncomputable def c2903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2903tl c2903tr
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c2903t⟩
theorem c2903tlll_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tlll.values = true := by
  decide +kernel
theorem c2903tllr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tllr.values = true := by
  decide +kernel
theorem c2903tll_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2903tlll c2903tllr (by decide +kernel) c2903tlll_closed c2903tllr_closed
theorem c2903tlrl_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tlrl.values = true := by
  decide +kernel
theorem c2903tlrr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tlrr.values = true := by
  decide +kernel
theorem c2903tlr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2903tlrl c2903tlrr (by decide +kernel) c2903tlrl_closed c2903tlrr_closed
theorem c2903tl_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2903tll c2903tlr (by decide +kernel) c2903tll_closed c2903tlr_closed
theorem c2903trll_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trll.values = true := by
  decide +kernel
theorem c2903trlr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trlr.values = true := by
  decide +kernel
theorem c2903trl_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2903trll c2903trlr (by decide +kernel) c2903trll_closed c2903trlr_closed
theorem c2903trrl_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trrl.values = true := by
  decide +kernel
theorem c2903trrr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trrr.values = true := by
  decide +kernel
theorem c2903trr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3903) c2903trrl c2903trrr (by decide +kernel) c2903trrl_closed c2903trrr_closed
theorem c2903tr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c2903trl c2903trr (by decide +kernel) c2903trl_closed c2903trr_closed
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2903tl c2903tr (by decide +kernel) c2903tl_closed c2903tr_closed
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 757548477
noncomputable def c2904tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c2904tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4fccf3303cccf33fcc
noncomputable def c2904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2904tll c2904tlr
noncomputable def c2904trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ff7ffdc0c83fdffc4cfdf3f73fd
noncomputable def c2904trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c2904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2904trl c2904trr
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2904t⟩
theorem c2904tll_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tll.values = true := by
  decide +kernel
theorem c2904tlr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tlr.values = true := by
  decide +kernel
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2904tll c2904tlr (by decide +kernel) c2904tll_closed c2904tlr_closed
theorem c2904trl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904trl.values = true := by
  decide +kernel
theorem c2904trr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904trr.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2904trl c2904trr (by decide +kernel) c2904trl_closed c2904trr_closed
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 709572477
noncomputable def c2905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce30cc032c3c4cfdc0c83cccf3000c00c3c3030300f1
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2905t⟩
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  decide +kernel
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 712772477
noncomputable def c2906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc00f000c0c30f0c30f0
noncomputable def c2906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff3003103c73cc3333ccc0f30fcc
noncomputable def c2906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2906tll c2906tlr
noncomputable def c2906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f403dcfc4ff1ffc40fd
noncomputable def c2906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00e3ff7ffdc0c80ce
noncomputable def c2906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2906trl c2906trr
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2906t⟩
theorem c2906tll_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tll.values = true := by
  decide +kernel
theorem c2906tlr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tlr.values = true := by
  decide +kernel
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2906tll c2906tlr (by decide +kernel) c2906tll_closed c2906tlr_closed
theorem c2906trl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906trl.values = true := by
  decide +kernel
theorem c2906trr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906trr.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2906trl c2906trr (by decide +kernel) c2906trl_closed c2906trr_closed
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 715972477
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce30cf03233f4032003b3cc03c4c0c00c3c300f330f1
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 728772477
noncomputable def c2908tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c2908tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f0c4331ccc7fcc0f333cc3f30c31
noncomputable def c2908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2908tll c2908tlr
noncomputable def c2908trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdffc4cfdf3f73f103c70f10fc4ff1
noncomputable def c2908trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00e3ff7ffdc0c80ce
noncomputable def c2908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2908trl c2908trr
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2908t⟩
theorem c2908tll_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tll.values = true := by
  decide +kernel
theorem c2908tlr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tlr.values = true := by
  decide +kernel
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2908tll c2908tlr (by decide +kernel) c2908tll_closed c2908tlr_closed
theorem c2908trl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908trl.values = true := by
  decide +kernel
theorem c2908trr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908trr.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2908trl c2908trr (by decide +kernel) c2908trl_closed c2908trr_closed
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 731972477
noncomputable def c2909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f4fccff300f1f0303cc00c3c3030333cc
noncomputable def c2909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0ce30cccf33ccbf32c0c8332ccc80ce
noncomputable def c2909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2909tl c2909tr
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2909t⟩
theorem c2909tl_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tl.values = true := by
  decide +kernel
theorem c2909tr_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tr.values = true := by
  decide +kernel
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2909tl c2909tr (by decide +kernel) c2909tl_closed c2909tr_closed
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 735172477
noncomputable def c2910tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c2910tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4fccf3303cccf33fcc
noncomputable def c2910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2910tll c2910tlr
noncomputable def c2910trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e3ff7ffdc0c83fdffc4cfdf3f73fd
noncomputable def c2910trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc33c3383cecf3bc33
noncomputable def c2910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2910trl c2910trr
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2910t⟩
theorem c2910tll_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tll.values = true := by
  decide +kernel
theorem c2910tlr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tlr.values = true := by
  decide +kernel
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2910tll c2910tlr (by decide +kernel) c2910tll_closed c2910tlr_closed
theorem c2910trl_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910trl.values = true := by
  decide +kernel
theorem c2910trr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910trr.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2910trl c2910trr (by decide +kernel) c2910trl_closed c2910trr_closed
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 741572477
noncomputable def c2911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe30cf0f133f70320f333cc00c3c3030300f1
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2911t⟩
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  decide +kernel
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 744772477
noncomputable def c2912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03e03f8cfdc3c4c3dc0c8c310f333cc0330030f0c0c0cc3300f1
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2912t⟩
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  decide +kernel
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 747972477
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc00c3c3030333cc
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe30ccc3ef3f7032f0c80fe
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 757572477
noncomputable def c2914tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c2914tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc3333ccc0f30fcc
noncomputable def c2914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2914tll c2914tlr
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3fecff80fec0cb03ec3f8ffd0ff73fd33f73f13fc7ff1f3f7ffd
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2914t⟩
theorem c2914tll_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tll.values = true := by
  decide +kernel
theorem c2914tlr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tlr.values = true := by
  decide +kernel
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2914tll c2914tlr (by decide +kernel) c2914tll_closed c2914tlr_closed
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 760772477
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cf30fccff30cccf330c0c00c3c30f0303cc
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f8c33c0cb03e03fbff133f73f1f3c43f13fc7cfd
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 767172477
noncomputable def c2916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cf30fccff30cccf330c0c00c3c30f0303cc
noncomputable def c2916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcf0fe30cf03ef3f703203f8cf3
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2916t⟩
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  decide +kernel
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  decide +kernel
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 709580477
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c4fccff330f1f3300cc333000c00c3c3030303cc
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330f3b3ce033800ec03b0ce00c8ffdfff43fd33f7cfdcff7032
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 712780477
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c403103c43f13f30cccf333c3000c0c303033fcc
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38c33c03bffdc0cb0cecff7cfd0ff70fd00f40fd33f4ffd
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 715980477
noncomputable def c2919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4cfdcfc70f10fc4ff1ff33ccc3f30c0c00c3c3033300f1
noncomputable def c2919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce30cf0cec0380ce0f38032c0c8ffd0ff73fdfff400e
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2919t⟩
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tl.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tr.values = true := by
  decide +kernel
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 725580477
noncomputable def c2920tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b18c7d0000a3b3e930002becfa4c000b67ce930002b18fa4c000000006014748000180000a0001430002d98fa4c
noncomputable def c2920tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e732810000000ca0400031f3281000167cca04002d9f67d0000a3b31f40002becc7d0016201d9f40058807ba64
noncomputable def c2920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764987344) c2920tll c2920tlr
noncomputable def c2920trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a318c63e000a3de62a40028ecf9c501540000e08055007bc9d0001663e6540003ecf995000167ce654aa38003da5
noncomputable def c2920trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a8e000120c05a3ecfb4e2c68000edb805a59f663e01683b318f805a3ecc63e016801d98f805a0ecfb4e
noncomputable def c2920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24253089342) c2920trl c2920trr
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51968405) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3dd9f600ed67cdf678ecfb31ec63df660eccb318c6300018000), (unpackWindows 5 3 5 0xb10154551c0028000), c2920t⟩
theorem c2920tll_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920tll.values = true := by
  decide +kernel
theorem c2920tlr_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920tlr.values = true := by
  decide +kernel
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764987344) c2920tll c2920tlr (by decide +kernel) c2920tll_closed c2920tlr_closed
theorem c2920trl_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920trl.values = true := by
  decide +kernel
theorem c2920trr_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920trr.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24253089342) c2920trl c2920trr (by decide +kernel) c2920trl_closed c2920trr_closed
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51968405) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 728780477
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fcc40f1f0c7fcc30c4f31f330c0c3333cf000c3c30ffc0fcc
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38c33c03bffdc0cb0cecff7cfd0ff7ff1cfc4ff133f4ffd
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 731980477
noncomputable def c2922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7ff133f73f1c3c43f13fc7fccf330fccf030030f0c0c0c33300f1
noncomputable def c2922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f0cfcf3cf3b00ec338c333cc8c32f0cbffdcff4ffdc0cbf32
noncomputable def c2922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2922tl c2922tr
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2922t⟩
theorem c2922tl_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tl.values = true := by
  decide +kernel
theorem c2922tr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tr.values = true := by
  decide +kernel
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2922tl c2922tr (by decide +kernel) c2922tl_closed c2922tr_closed
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 735180477
noncomputable def c2923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7fcc03c43f1f330c0c3333cf000c3c30ffc0fcc
noncomputable def c2923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff3330cf0cecf3bc33c0c8ffdfff43fd33f7cfdcff700e
noncomputable def c2923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2923tl c2923tr
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2923t⟩
theorem c2923tl_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tl.values = true := by
  decide +kernel
theorem c2923tr_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tr.values = true := by
  decide +kernel
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2923tl c2923tr (by decide +kernel) c2923tl_closed c2923tr_closed
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 741580477
noncomputable def c2924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f1ff300f10fc4cccf333c3000c0c303030fcc
noncomputable def c2924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff4cfd03f70fdf3f4ffd
noncomputable def c2924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2924tl c2924tr
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2924t⟩
theorem c2924tl_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tl.values = true := by
  decide +kernel
theorem c2924tr_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tr.values = true := by
  decide +kernel
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2924tl c2924tr (by decide +kernel) c2924tl_closed c2924tr_closed
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 744780477
noncomputable def c2925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303330c31
noncomputable def c2925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff4cfd03f70fdf3f4ffd
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2925t⟩
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tl.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tr.values = true := by
  decide +kernel
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 747980477
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f4ff10fc73f1ffc40f13f33fcc3330030f0c0c0cf3330f1
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfffe30cf3fe33fbcfe3ffbc3ec0f8c3e30c8ffdfff7032f0cb0fe
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 757580477
noncomputable def c2927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c43f1ff33ccc3f300f13030ff0ffc0cf000c3c30f3c0ccc
noncomputable def c2927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff4cfd3fc7ff1f3f4ffd
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2927t⟩
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tl.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tr.values = true := by
  decide +kernel
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 760780477
noncomputable def c2928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc70f1ff300f133c4cccf330c0c00c3c30f030fcc
noncomputable def c2928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff4cfd3fc7ff1f3f4ffd
noncomputable def c2928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2928tl c2928tr
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2928t⟩
theorem c2928tl_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tl.values = true := by
  decide +kernel
theorem c2928tr_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tr.values = true := by
  decide +kernel
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2928tl c2928tr (by decide +kernel) c2928tl_closed c2928tr_closed
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 767180477
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f13f30cccf330c0c00c3c30f033fcc
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3fe30cfcf3c0fbffdc0cb3fdf3f43fd3ff70fe
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 709588477
noncomputable def c2930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38c33c0c800e0f380f1c3c4c0c00c3c300330cfd
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2930t⟩
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  decide +kernel
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 715988477
noncomputable def c2931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce30cc0cec0c800e0f3b0f133f4c0c00c3c3003c4032
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2931t⟩
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  decide +kernel
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2932M : Machine 4 := unpackMachine4 731988477
noncomputable def c2932tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7cee9cbd0cbf34beef432fceefbbd0cbf3cbeef40002800050c000000006014748000180cbf200006032fc807bbd0
noncomputable def c2932tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7c8f7796ccbf3ba5e5b007cf29796ccbf3ca5e5b32fc800396c01f3ca72f432fcf29cbd02bf2000e5b007cee9796c
noncomputable def c2932tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503869774800) c2932tllll c2932tlllr
noncomputable def c2932tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7cd394bf0cbf23dd2fc007cdf74bf0cbf37dd2fc32fcd39796c01f37dde5b32fcdf7796c01f34e5e5b007c8f74bf0
noncomputable def c2932tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfca5f794f97ee97de57e5fba5f795f978003de50000000ca04aa38003da53e5e000f794003ee97de5
noncomputable def c2932tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503841430512) c2932tllrl c2932tllrr
noncomputable def c2932tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503770007916) c2932tlll c2932tllr
noncomputable def c2932tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382000f4e5f794f97d397de57e5f4e5f794f97df77de57e5fca5f794f978f77de57e5e3ddf795f97df77de5
noncomputable def c2932tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ba7287800052fba1e0001cbee878000539481600017dd0e0800053943827e640001838055007ba1e
noncomputable def c2932tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120128386) c2932tlrll c2932tlrlr
noncomputable def c2932tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xafceefba3e2bf34bee8fb2fcd2fba3e01f3bbee8fb2fc807ba3e000a3dd1ea807c807ba3e2bf201ee8f807cd2fba3e
noncomputable def c2932tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbca728f8afcee9ca3ecbf3ba728f8002ee9ca3e01f3cbee8f8afcf2fba3ecbf3cbee8f807cee9ca3e
noncomputable def c2932tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503870163518) c2932tlrrl c2932tlrrr
noncomputable def c2932tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120179230) c2932tlrl c2932tlrr
noncomputable def c2932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071580282341) c2932tll c2932tlr
noncomputable def c2932trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xafcf28c7ca2bf3ba31f2b2fcee8c7ca01f3ca31f2b2fc800c7ca2bf3ca728fb2fcf29ca3e2bf20031f2807cee8c7ca
noncomputable def c2932trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fcd38c7cacbf37db1f2807cd38c7ca2bf34e31f2807cdf6c7ca01f23db1f28afc8f6c7cacbf23db1f28afcdf6c7ca
noncomputable def c2932trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503873902538) c2932trlll c2932trllr
noncomputable def c2932trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f9952fb65e3e6401ed979f99007b65e3e654bed978f99539465e7e643dd1978f995f7465e7e657dd1979f99539465e
noncomputable def c2932trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe3dd3998f99729c65e7e65ca71978f996e9c65e7e65bbed978f9972fb65e7e65cbed979f996e9c65e
noncomputable def c2932trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071979148894) c2932trlrl c2932trlrr
noncomputable def c2932trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071878981214) c2932trll c2932trlr
noncomputable def c2932trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf97d394e667e5f7dd3998003d394e66015f4e53998057df74e663e5e3dd3999f978f74e66000f7dd3998f97df74e66
noncomputable def c2932trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7e5f4e532cdf97df74cb33e5f4e532cdf978f74cb32a8e000120df978000cb33e5e3dd32ccf97df74cb3
noncomputable def c2932trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171059392102) c2932trrll c2932trrlr
noncomputable def c2932trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f97ee9ccb33e5fcbef2cdf97f2fbcb33e5fba732ccf97eefbcb37e5e01ef2ccf97d2fbcb37e5f4bef2cdf97eefbcb3
noncomputable def c2932trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfca7334c003f2fbcd3000fba7334c003d2fbcd37e5fca732cc003d394cc3015e01ef34c003eefbcd3
noncomputable def c2932trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071580302515) c2932trrrl c2932trrrr
noncomputable def c2932trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071460629683) c2932trrl c2932trrr
noncomputable def c2932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23504309862) c2932trl c2932trr
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33540393534) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xe539ba7397deefba5f601ee9cbdf771eefca5f74bd394bee83dd00018000), (unpackWindows 11 3 5 0x197e4afc80f97e5e7cbc05780aa2a8e001c0028000), c2932t⟩
theorem c2932tllll_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tllll.values = true := by
  decide +kernel
theorem c2932tlllr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tlllr.values = true := by
  decide +kernel
theorem c2932tlll_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503869774800) c2932tllll c2932tlllr (by decide +kernel) c2932tllll_closed c2932tlllr_closed
theorem c2932tllrl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tllrl.values = true := by
  decide +kernel
theorem c2932tllrr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tllrr.values = true := by
  decide +kernel
theorem c2932tllr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503841430512) c2932tllrl c2932tllrr (by decide +kernel) c2932tllrl_closed c2932tllrr_closed
theorem c2932tll_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503770007916) c2932tlll c2932tllr (by decide +kernel) c2932tlll_closed c2932tllr_closed
theorem c2932tlrll_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tlrll.values = true := by
  decide +kernel
theorem c2932tlrlr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tlrlr.values = true := by
  decide +kernel
theorem c2932tlrl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120128386) c2932tlrll c2932tlrlr (by decide +kernel) c2932tlrll_closed c2932tlrlr_closed
theorem c2932tlrrl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tlrrl.values = true := by
  decide +kernel
theorem c2932tlrrr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tlrrr.values = true := by
  decide +kernel
theorem c2932tlrr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503870163518) c2932tlrrl c2932tlrrr (by decide +kernel) c2932tlrrl_closed c2932tlrrr_closed
theorem c2932tlr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120179230) c2932tlrl c2932tlrr (by decide +kernel) c2932tlrl_closed c2932tlrr_closed
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071580282341) c2932tll c2932tlr (by decide +kernel) c2932tll_closed c2932tlr_closed
theorem c2932trlll_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trlll.values = true := by
  decide +kernel
theorem c2932trllr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trllr.values = true := by
  decide +kernel
theorem c2932trll_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503873902538) c2932trlll c2932trllr (by decide +kernel) c2932trlll_closed c2932trllr_closed
theorem c2932trlrl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trlrl.values = true := by
  decide +kernel
theorem c2932trlrr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trlrr.values = true := by
  decide +kernel
theorem c2932trlr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071979148894) c2932trlrl c2932trlrr (by decide +kernel) c2932trlrl_closed c2932trlrr_closed
theorem c2932trl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071878981214) c2932trll c2932trlr (by decide +kernel) c2932trll_closed c2932trlr_closed
theorem c2932trrll_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trrll.values = true := by
  decide +kernel
theorem c2932trrlr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trrlr.values = true := by
  decide +kernel
theorem c2932trrl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171059392102) c2932trrll c2932trrlr (by decide +kernel) c2932trrll_closed c2932trrlr_closed
theorem c2932trrrl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trrrl.values = true := by
  decide +kernel
theorem c2932trrrr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trrrr.values = true := by
  decide +kernel
theorem c2932trrr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071580302515) c2932trrrl c2932trrrr (by decide +kernel) c2932trrrl_closed c2932trrrr_closed
theorem c2932trr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071460629683) c2932trrl c2932trrr (by decide +kernel) c2932trrl_closed c2932trrr_closed
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23504309862) c2932trl c2932trr (by decide +kernel) c2932trl_closed c2932trr_closed
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33540393534) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 744788477
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0320ffb3fe03c70f100c3c303030cfd
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 747988477
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfdc0c80f100c3c3030330f1
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfffe30cf3fe33fbcfe0ff8ffe
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 760788477
noncomputable def c2935tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc733f13cfc7f0f1003c4f0f10cfc4f3ccfc33033ccfc03000303c0c0300c3c333f3cc
noncomputable def c2935tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303330ffbc3fef03fbc03e303f803fe300c830fdcc3f4fff10ffc73ff1fffc7c032
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2935t⟩
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 2) c2935tl.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 2) c2935tr.values = true := by
  decide +kernel
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 2) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 767188477
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fbc032f00fb30fd003c430fd300c8f3ccfc33033ccfc03000303c0c0300c3c333f3cc
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff303fccf3f3fcfcc3ff30cfccf0f3fc3cfc3fe00ff8c3fecc0cf33f3
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 2) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 2) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 2) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 16066396477
noncomputable def c2937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03230cc3ff03c70f100c3c303030cfd
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2937t⟩
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  decide +kernel
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 18626396477
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40f100c3c3030330f1
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 821468477
noncomputable def c2939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7c3103c4fcc3333cccff33ff0cfc0ff0f3c0030f0c0cf00fc0c0c
noncomputable def c2939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3fecff80fec0cb03ec3f8fcd0f373cd33373f13fc7ff1f337fcd
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2939t⟩
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tl.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tr.values = true := by
  decide +kernel
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 2050292477
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c730c3c33f0c3033c0c00c3030f0c030c
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c3c8c333337ccdc3c4cf1f3c7032
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 3330292477
noncomputable def c2941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf031003c7330ccc030330c300c43330cccc3f030000c3303000cc0300c
noncomputable def c2941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc03f330f303c8ccf2cc0cc0ccd33334c0cd033c4ccf13c334c032
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3300), c2941t⟩
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941tl.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941tr.values = true := by
  decide +kernel
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 2) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 4610292477
noncomputable def c2942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f0cfc3030c00c3c30303330c
noncomputable def c2942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0f230cf032c3c4ccdf3340f2
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2942t⟩
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tl.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tr.values = true := by
  decide +kernel
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 5890292477
noncomputable def c2943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313c33f0c30c430c00c3c30303330c
noncomputable def c2943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3cb03330cf032c3c4ccdf3340f2
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2943t⟩
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tl.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tr.values = true := by
  decide +kernel
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 8450292477
noncomputable def c2944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c730c3c33f0cc030c0c00c3c30003030c
noncomputable def c2944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb0f230cc032c3c4ccdf337032
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2944t⟩
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tl.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tr.values = true := by
  decide +kernel
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 9730292477
noncomputable def c2945tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33000cc303303f0c03c30cf0c3fc303c0c03030cc0c0c030000c30030f00c3f030
noncomputable def c2945tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f033fc0c0f030f00cfc0333c0c0c033f0f0ff3c0f3300ccc33330fccc3300c
noncomputable def c2945tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246576) c2945tlll c2945tllr
noncomputable def c2945tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c4f331ffc333f0c3fc30f031fcc33330c3cc33c30cc0c30c30c0cc303f0c
noncomputable def c2945tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c4fcf1f33c70cf1333c43cf1fc3c730f13c3c7c0f1c03c4c0f10c3c40cf1
noncomputable def c2945tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2945tlrl c2945tlrr
noncomputable def c2945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c2945tll c2945tlr
noncomputable def c2945trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cd3cc3400cd30c37cc0d3f037c30dc3034f00d03034c00d00037000df0034cc0d
noncomputable def c2945trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff334f3cdcf337cccd0f334fccdc3337f0cd0333730cdf033430cd3c334cccd
noncomputable def c2945trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2945trll c2945trlr
noncomputable def c2945trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cbccf2033c8c0f2f03cb0cf2003c8c332f0cc8cc32300cbc032f30cb00f2
noncomputable def c2945trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33f3ccf0cc3c3c0fcf03f330f0c03f30f3cf3cf3c33f0fcb3033ccccf300f
noncomputable def c2945trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2945trrl c2945trrr
noncomputable def c2945tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c2945trl c2945trr
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2945t⟩
theorem c2945tlll_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945tlll.values = true := by
  decide +kernel
theorem c2945tllr_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945tllr.values = true := by
  decide +kernel
theorem c2945tll_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246576) c2945tlll c2945tllr (by decide +kernel) c2945tlll_closed c2945tllr_closed
theorem c2945tlrl_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945tlrl.values = true := by
  decide +kernel
theorem c2945tlrr_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945tlrr.values = true := by
  decide +kernel
theorem c2945tlr_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2945tlrl c2945tlrr (by decide +kernel) c2945tlrl_closed c2945tlrr_closed
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c2945tll c2945tlr (by decide +kernel) c2945tll_closed c2945tlr_closed
theorem c2945trll_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945trll.values = true := by
  decide +kernel
theorem c2945trlr_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945trlr.values = true := by
  decide +kernel
theorem c2945trl_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2945trll c2945trlr (by decide +kernel) c2945trll_closed c2945trlr_closed
theorem c2945trrl_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945trrl.values = true := by
  decide +kernel
theorem c2945trrr_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945trrr.values = true := by
  decide +kernel
theorem c2945trr_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2945trrl c2945trrr (by decide +kernel) c2945trrl_closed c2945trrr_closed
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c2945trl c2945trr (by decide +kernel) c2945trl_closed c2945trr_closed
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 2) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 12290292477
noncomputable def c2946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7f0c30c7c310c3330c00c3c303030f0c
noncomputable def c2946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f303cc33f0cc00fc3c8033f33703203cb033
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2946t⟩
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tl.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tr.values = true := by
  decide +kernel
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 14850292477
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f0cfc3030c00c3c30303330c
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0f230cf032c3c4ccdf3340f2
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 16130292477
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f0cfc3030c00c3c30303330c
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0f230cf032c3c4ccdf3340f2
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 17410292477
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13c33f0cf0c430c00c3c30303330c
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3c8c33f0cfc323337ccdc0c80f2
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 18690292477
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13c33f0cf0c430c00c3c30303330c
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cc0f23337ccdc0cb0f2
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 22530292477
noncomputable def c2951tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4330cccc30f0310ccc33330000c3f03000cc0300c
noncomputable def c2951tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccfcccf2cc0cf303f33334c03230334f0cd03334c0f2
noncomputable def c2951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2951tl c2951tr
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3300), c2951t⟩
theorem c2951tl_closed : every (GhostNGram.checkLocal c2951M c2951S 2) c2951tl.values = true := by
  decide +kernel
theorem c2951tr_closed : every (GhostNGram.checkLocal c2951M c2951S 2) c2951tr.values = true := by
  decide +kernel
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 2) c2951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2951tl c2951tr (by decide +kernel) c2951tl_closed c2951tr_closed
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 25090292477
noncomputable def c2952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13337f0cf0c40f10c3330c00c3c303030f0c
noncomputable def c2952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcff3ffccc3f30cc3f3c0c80f2c3cb3f3
noncomputable def c2952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2952tl c2952tr
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2952t⟩
theorem c2952tl_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tl.values = true := by
  decide +kernel
theorem c2952tr_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tr.values = true := by
  decide +kernel
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2952tl c2952tr (by decide +kernel) c2952tl_closed c2952tr_closed
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 773508477
noncomputable def c2953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7cccf0c40f1c3c0c0c00c3c3003c0ccc
noncomputable def c2953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e30cc30ecc38f0ef3370323fc7ff1333700e
noncomputable def c2953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2953tl c2953tr
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2953t⟩
theorem c2953tl_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tl.values = true := by
  decide +kernel
theorem c2953tr_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tr.values = true := by
  decide +kernel
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2953tl c2953tr (by decide +kernel) c2953tl_closed c2953tr_closed
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 776708477
noncomputable def c2954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc38c33cc3b0320c38f0e33340f1c3c4c0c00c3c30f0c7ccd
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2954t⟩
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  decide +kernel
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 783108477
noncomputable def c2955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f13034ccd30c7c3100c3c3030300f1
noncomputable def c2955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc03330cc0f3cc38f0e003b00e0c3bf0e
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2955t⟩
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tl.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tr.values = true := by
  decide +kernel
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 789508477
noncomputable def c2956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f13c034f031c3030cc0c003c4c00c0c030000c000c3f030c00300c0c
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc30f30cc3b330e0c0cf03320c038c032000cb003200ccb300e
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c2956t⟩
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956tl.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 792708477
noncomputable def c2957tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7dfbec56b01f7ee2b5ac03dfbec56b01f7ed6b5ac07dfa3ad6b00f7ed6b5ac03dfb8ad6b01f7e8075ac07dfa000eb00f7e8075ac03dfb0f62ac000000001803a4a0000600002800050c3dfa000eb00f7e8eb5ac0
noncomputable def c2957tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7bd6b587501ee3ad61d4afb8eb587501ee01d61d4002d61ec3d01ef0f619b4afb80758750154387b0740007b1b8150001867b0740007b1228151d20000a04000000328151d2000e054000561ec1d
noncomputable def c2957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742231496) c2957tll c2957tlr
noncomputable def c2957trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x10f60e0800063703820000cf60e08afbe2b0ef92bef5ac3be407be2b0ef901540000e08afb8eb0ef92bee01c3be407b8eb0ef901efec33be407be2b58752bef8ad61d407bfb1587501ee01c3be407bd6b0ef9
noncomputable def c2957trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x57d61ebe3015e387af8c003d61ebe3000f867af8caa38000483000fec6ef0c0038e1ebe3015f5ac3d780578eb0f5e000f5ac3d78003fb0cf5e2a8e01c3c98002c3d87aa000e3ac3d78003e2b0f5e
noncomputable def c2957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71141654) c2957trl c2957trr
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754797205621) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x561e1c3d867bd8dc3d8f62b8ad6b5a8eb500eb8ac2b580eb000e1ec300018000), (unpackWindows 9 3 5 0x15f701ee02bc05528e92a8e001c0028000), c2957t⟩
theorem c2957tll_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tll.values = true := by
  decide +kernel
theorem c2957tlr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tlr.values = true := by
  decide +kernel
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742231496) c2957tll c2957tlr (by decide +kernel) c2957tll_closed c2957tlr_closed
theorem c2957trl_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957trl.values = true := by
  decide +kernel
theorem c2957trr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957trr.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71141654) c2957trl c2957trr (by decide +kernel) c2957trl_closed c2957trr_closed
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754797205621) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 795908477
noncomputable def c2958tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ef339ce6e1bbc80739b83ef239ce6e1bbc8e739b83ef2000e6e1bbc80039b800000000600e928000180000a0001430fbc80739b8
noncomputable def c2958tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfbcddd79b86ef2375e6e0fbccdd79b86ef3375e6e1bbcbaf39b83ef379ce6e1bbcde739b83ef2ebce6e0fbc8dd79b8
noncomputable def c2958tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1906108217784) c2958tlll c2958tllr
noncomputable def c2958tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7d8ddccd151d20000a04000000328151d2000dc54fbcde6ebf03ef201bafc0fbc8e6ebf03ef339bafc0fbcbaeebf0
noncomputable def c2958tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaddde7376501f739cdd94addce7376501f779cdd9407d8e7376501f7777334407d80737652b7601cdd94add8e73765
noncomputable def c2958tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33770294481) c2958tlrl c2958tlrr
noncomputable def c2958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1906124356024) c2958tll c2958tlr
noncomputable def c2958trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7dce6ecf12b7601bb3c407d8e6ecf12b7639bb3c407dddd77652b76ebcdd9407d8dd776501f7375dd9407d806ecf1
noncomputable def c2958trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550ddca1e0001ca40e080003b943820000ee52058addbaeecf101f779bb3c4addde6ecf101f6ebbb3c40550000382
noncomputable def c2958trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 746735463665) c2958trll c2958trlr
noncomputable def c2958trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3de6ee6e015a39bb9b8003ce6ee6e015b39bb9b8002cddca3600017772878aa3806ee26000aee51aa80038e6ee6e
noncomputable def c2958trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56dddcdd3000f377374c056cddcdd3000f777374c0038ddcdd3000eebbb9b8aa38000483000eee5370c0568ddcdd3
noncomputable def c2958trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23318687342) c2958trrl c2958trrr
noncomputable def c2958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81644062) c2958trl c2958trr
noncomputable def c2958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33750464357) c2958tl c2958tr
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x177726ee0ddcbbaf375c6ebbb9475e779ce7398e7300e6ebbaf374e6e1cdc01b80018000), (unpackWindows 9 3 5 0x15bb01f602b405528e92a8e001c0028000), c2958t⟩
theorem c2958tlll_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tlll.values = true := by
  decide +kernel
theorem c2958tllr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tllr.values = true := by
  decide +kernel
theorem c2958tll_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1906108217784) c2958tlll c2958tllr (by decide +kernel) c2958tlll_closed c2958tllr_closed
theorem c2958tlrl_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tlrl.values = true := by
  decide +kernel
theorem c2958tlrr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tlrr.values = true := by
  decide +kernel
theorem c2958tlr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33770294481) c2958tlrl c2958tlrr (by decide +kernel) c2958tlrl_closed c2958tlrr_closed
theorem c2958tl_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1906124356024) c2958tll c2958tlr (by decide +kernel) c2958tll_closed c2958tlr_closed
theorem c2958trll_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958trll.values = true := by
  decide +kernel
theorem c2958trlr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958trlr.values = true := by
  decide +kernel
theorem c2958trl_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 746735463665) c2958trll c2958trlr (by decide +kernel) c2958trll_closed c2958trlr_closed
theorem c2958trrl_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958trrl.values = true := by
  decide +kernel
theorem c2958trrr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958trrr.values = true := by
  decide +kernel
theorem c2958trr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23318687342) c2958trrl c2958trrr (by decide +kernel) c2958trrl_closed c2958trrr_closed
theorem c2958tr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81644062) c2958trl c2958trr (by decide +kernel) c2958trl_closed c2958trr_closed
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33750464357) c2958tl c2958tr (by decide +kernel) c2958tl_closed c2958tr_closed
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 805508477
noncomputable def c2959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ccdc3c7c0df337c31ffc0c0cf3c0030f0c0cf03fc00f1
noncomputable def c2959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fccc333cfbf3e33cc33e30fbc3e3ccb0320ccb332fccb33e
noncomputable def c2959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2959tl c2959tr
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2959t⟩
theorem c2959tl_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tl.values = true := by
  decide +kernel
theorem c2959tr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tr.values = true := by
  decide +kernel
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2959tl c2959tr (by decide +kernel) c2959tl_closed c2959tr_closed
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 808708477
noncomputable def c2960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7c0c00c3c303033c31
noncomputable def c2960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccf3efcf833e3337ccdc0cb33e
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2960t⟩
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tl.values = true := by
  decide +kernel
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tr.values = true := by
  decide +kernel
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 815108477
noncomputable def c2961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc0d3337ccdf0c40f100c3c3030330f1
noncomputable def c2961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3ef0f833eccfbf3e
noncomputable def c2961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2961tl c2961tr
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2961t⟩
theorem c2961tl_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tl.values = true := by
  decide +kernel
theorem c2961tr_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tr.values = true := by
  decide +kernel
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2961tl c2961tr (by decide +kernel) c2961tl_closed c2961tr_closed
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 821508477
noncomputable def c2962tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03030cc0f3c33cf03f3c0f0f0033c030f0000c3f030cc3c0ccf0
noncomputable def c2962tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c337f0cd00fc433f1ccfc4fccc3c0c43ccc03330cccccf33000f1
noncomputable def c2962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c2962tll c2962tlr
noncomputable def c2962trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f8033e0fccb3f32300fb33cd300c8c3cdff33403cd0cf340f32
noncomputable def c2962trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf3f333cfbcf3ecc0ccf33e03cf8333e30cfbc33ecccfb0f3e
noncomputable def c2962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c2962trl c2962trr
noncomputable def c2962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2962tl c2962tr
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 5 3 2 0xfcc3300), c2962t⟩
theorem c2962tll_closed : every (GhostNGram.checkLocal c2962M c2962S 2) c2962tll.values = true := by
  decide +kernel
theorem c2962tlr_closed : every (GhostNGram.checkLocal c2962M c2962S 2) c2962tlr.values = true := by
  decide +kernel
theorem c2962tl_closed : every (GhostNGram.checkLocal c2962M c2962S 2) c2962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c2962tll c2962tlr (by decide +kernel) c2962tll_closed c2962tlr_closed
theorem c2962trl_closed : every (GhostNGram.checkLocal c2962M c2962S 2) c2962trl.values = true := by
  decide +kernel
theorem c2962trr_closed : every (GhostNGram.checkLocal c2962M c2962S 2) c2962trr.values = true := by
  decide +kernel
theorem c2962tr_closed : every (GhostNGram.checkLocal c2962M c2962S 2) c2962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c2962trl c2962trr (by decide +kernel) c2962trl_closed c2962trr_closed
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 2) c2962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2962tl c2962tr (by decide +kernel) c2962tl_closed c2962tr_closed
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 3330316477
noncomputable def c2963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3f03230cf30f33340f1c3c4c0c00c3c30f0c7ccd
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2963t⟩
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963t.values = true := by
  decide +kernel
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 4610316477
noncomputable def c2964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030300f1
noncomputable def c2964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc0f03cb0f230cc30f
noncomputable def c2964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2964tl c2964tr
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2964t⟩
theorem c2964tl_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tl.values = true := by
  decide +kernel
theorem c2964tr_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tr.values = true := by
  decide +kernel
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2964tl c2964tr (by decide +kernel) c2964tl_closed c2964tr_closed
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 5890316477
noncomputable def c2965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f13034ccd30c7c3100c3c3030300f1
noncomputable def c2965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc3cc00f00ccc3303cf00f
noncomputable def c2965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2965tl c2965tr
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2965t⟩
theorem c2965tl_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tl.values = true := by
  decide +kernel
theorem c2965tr_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tr.values = true := by
  decide +kernel
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2965tl c2965tr (by decide +kernel) c2965tl_closed c2965tr_closed
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 8450316477
noncomputable def c2966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f13c034f031c3030cc0c003c4c00c0c030000c000c3f030c00300c0c
noncomputable def c2966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330f0c3cc300fcc03f03320c0ccc032000cb003200ccb3033
noncomputable def c2966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2966tl c2966tr
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c2966t⟩
theorem c2966tl_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tl.values = true := by
  decide +kernel
theorem c2966tr_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tr.values = true := by
  decide +kernel
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2966tl c2966tr (by decide +kernel) c2966tl_closed c2966tr_closed
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2967M : Machine 4 := unpackMachine4 9730316477
noncomputable def c2967tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26601c37826f9c310db09be60dc36c26f9c370db0af6600014326f98000db000000000600e928000180000a00014326f98070db0
noncomputable def c2967tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x998370de09be70c43782bd9c310de0000a0dc3780099c310de09be601c3782bd98070de0000b0c43780af9c310de0
noncomputable def c2967tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754169875936) c2967tllll c2967tlllr
noncomputable def c2967tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x99807056c9be70dc3782bd9c370de0af6600015b0099c370de09be60dc3782bd98370de0000b0dc3780af9c370de0
noncomputable def c2967tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6218281af670dc15b147480002810000000ca06bd9837056c02670c415b2bd9c31056c02660dc15b0099c37056c
noncomputable def c2967tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013322671468) c2967tllrl c2967tllrr
noncomputable def c2967tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754173021664) c2967tlll c2967tllr
noncomputable def c2967tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48e189c14cd43862c77b350e18b1d557a000e7040006e1b81551d2000e0540006e188150001886e0540550e18b1d
noncomputable def c2967tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x155ee21b9c10012386e70555e8e1b9c10013886e70555eee189c10013886270555ee2189c10013b86270555e801b9c1
noncomputable def c2967tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1468490942913) c2967tlrll c2967tlrlr
noncomputable def c2967tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b378e1b84d0012386e1340578e1b84d4cde386e135337801b84d557bb86e704004ee1884d557bb862137b37801b84d
noncomputable def c2967tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b37ee1b84d0013b86e134057ee1b84d4cdfb86e137b37e21b84d0013886e134057e21b84d4cdf886e13555ee21b84d
noncomputable def c2967tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1468490954829) c2967tlrrl c2967tlrrr
noncomputable def c2967tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1323416001) c2967tlrl c2967tlrr
noncomputable def c2967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115442305) c2967tll c2967tlr
noncomputable def c2967trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13356218b55ecd58832d553356e0cb55ecd5b832d57b350e0cb554cd40032d57b35000cb554cd43832d55335620cb55
noncomputable def c2967trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1337ee0c9d9ecde3832765337e20c9d9ecdf8832767b37800c9d94cd5b862d57b356e18b554cde00327653378e0c9d9
noncomputable def c2967trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4068779068245) c2967trlll c2967trllr
noncomputable def c2967trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b37ee189d9ecdf8862764057ee189d94cdfb862764057e2189d9015e38627653378e189d9ecde3862765337e2189d9
noncomputable def c2967trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b356e18ac24cd58862b0bb356218ac24cd5b862b093350e18ac2ecd40000e093350003ac2ecd4000eb0bb350e18ac2
noncomputable def c2967trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c2967trlrl c2967trlrr
noncomputable def c2967trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4069462690265) c2967trll c2967trlr
noncomputable def c2967trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a380004834cd5b86eb0bb356e1bac22a8e000120d335621bac2ecd4006eb093350e1bac2ecd4386eb0bb35621bac2
noncomputable def c2967trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x99c1967ab00010dc309c09981967abaf660659eae6a38070c2700010dc120e6aa800060f2a8e01c309c0004310c27
noncomputable def c2967trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70321283) c2967trrll c2967trrlr
noncomputable def c2967trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26aa8070ee3000b0dc30fc099c370c3faf670dc30fc0998370c3f000b0c59eac099c3167abaf670c59eaebd98370c3f
noncomputable def c2967trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26aac370c779aaa0dc19be6aac37066f9aab0c431de6aa807066f9aaa0dc3b8e6aac370ee39aaa00019be6aac31066f
noncomputable def c2967trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657178685155) c2967trrrl c2967trrrr
noncomputable def c2967trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013390985131) c2967trrl c2967trrr
noncomputable def c2967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319897250498) c2967trl c2967trr
noncomputable def c2967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1468591618125) c2967tl c2967tr
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x6e1bc436386c00dee18c43038621b80370862001c3706620c1c1800300018000), (unpackWindows 16 3 5 0x557b3556bd98133ecde99bc057f66a4cd402a947480099a8e551c0028000), c2967t⟩
theorem c2967tllll_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tllll.values = true := by
  decide +kernel
theorem c2967tlllr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tlllr.values = true := by
  decide +kernel
theorem c2967tlll_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754169875936) c2967tllll c2967tlllr (by decide +kernel) c2967tllll_closed c2967tlllr_closed
theorem c2967tllrl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tllrl.values = true := by
  decide +kernel
theorem c2967tllrr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tllrr.values = true := by
  decide +kernel
theorem c2967tllr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013322671468) c2967tllrl c2967tllrr (by decide +kernel) c2967tllrl_closed c2967tllrr_closed
theorem c2967tll_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754173021664) c2967tlll c2967tllr (by decide +kernel) c2967tlll_closed c2967tllr_closed
theorem c2967tlrll_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tlrll.values = true := by
  decide +kernel
theorem c2967tlrlr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tlrlr.values = true := by
  decide +kernel
theorem c2967tlrl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1468490942913) c2967tlrll c2967tlrlr (by decide +kernel) c2967tlrll_closed c2967tlrlr_closed
theorem c2967tlrrl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tlrrl.values = true := by
  decide +kernel
theorem c2967tlrrr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tlrrr.values = true := by
  decide +kernel
theorem c2967tlrr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1468490954829) c2967tlrrl c2967tlrrr (by decide +kernel) c2967tlrrl_closed c2967tlrrr_closed
theorem c2967tlr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1323416001) c2967tlrl c2967tlrr (by decide +kernel) c2967tlrl_closed c2967tlrr_closed
theorem c2967tl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115442305) c2967tll c2967tlr (by decide +kernel) c2967tll_closed c2967tlr_closed
theorem c2967trlll_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trlll.values = true := by
  decide +kernel
theorem c2967trllr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trllr.values = true := by
  decide +kernel
theorem c2967trll_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4068779068245) c2967trlll c2967trllr (by decide +kernel) c2967trlll_closed c2967trllr_closed
theorem c2967trlrl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trlrl.values = true := by
  decide +kernel
theorem c2967trlrr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trlrr.values = true := by
  decide +kernel
theorem c2967trlr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c2967trlrl c2967trlrr (by decide +kernel) c2967trlrl_closed c2967trlrr_closed
theorem c2967trl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4069462690265) c2967trll c2967trlr (by decide +kernel) c2967trll_closed c2967trlr_closed
theorem c2967trrll_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trrll.values = true := by
  decide +kernel
theorem c2967trrlr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trrlr.values = true := by
  decide +kernel
theorem c2967trrl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70321283) c2967trrll c2967trrlr (by decide +kernel) c2967trrll_closed c2967trrlr_closed
theorem c2967trrrl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trrrl.values = true := by
  decide +kernel
theorem c2967trrrr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trrrr.values = true := by
  decide +kernel
theorem c2967trrr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657178685155) c2967trrrl c2967trrrr (by decide +kernel) c2967trrrl_closed c2967trrrr_closed
theorem c2967trr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013390985131) c2967trrl c2967trrr (by decide +kernel) c2967trrl_closed c2967trrr_closed
theorem c2967tr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319897250498) c2967trl c2967trr (by decide +kernel) c2967trl_closed c2967trr_closed
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1468591618125) c2967tl c2967tr (by decide +kernel) c2967tl_closed c2967tr_closed
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 12290316477
noncomputable def c2968tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b7601bb36009d8dd99b8027797666e009d806ecd8027739ce6e009de6739b800000000600e928000180000a000143009dbb339b8
noncomputable def c2968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1399bb7640568dd6dd1015b975b744004ce6edd951d2000dc540048dd6dc12b76ecbb36147480002810000000ca04004e5d6dc1
noncomputable def c2968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42340642008) c2968tll c2968tlr
noncomputable def c2968trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb4120c056e5d976d01540000e08aa3800048300123765db40568dd976d001339cddb4004e67376d0012eccddb4004e5d976d
noncomputable def c2968trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2bb2eb37000199bac9c0003b2eb27000aeb51aacaa3806eb270001975920c00065d68170154375a87c0004e6eb27
noncomputable def c2968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81618051) c2968trl c2968trr
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1270017497) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x65d91bb397586eb3b33cce739cdd97666e9cdc01b80018000), (unpackWindows 7 3 5 0x2b405528e90012551c0028000), c2968t⟩
theorem c2968tll_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tll.values = true := by
  decide +kernel
theorem c2968tlr_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tlr.values = true := by
  decide +kernel
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42340642008) c2968tll c2968tlr (by decide +kernel) c2968tll_closed c2968tlr_closed
theorem c2968trl_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968trl.values = true := by
  decide +kernel
theorem c2968trr_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968trr.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81618051) c2968trl c2968trr (by decide +kernel) c2968trl_closed c2968trr_closed
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1270017497) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 16130316477
noncomputable def c2969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7c0c00c3c303033c31
noncomputable def c2969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfcc333337ccdc0c833f
noncomputable def c2969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2969tl c2969tr
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2969t⟩
theorem c2969tl_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969tl.values = true := by
  decide +kernel
theorem c2969tr_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969tr.values = true := by
  decide +kernel
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2969tl c2969tr (by decide +kernel) c2969tl_closed c2969tr_closed
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 17410316477
noncomputable def c2970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4ccdf337c3100c3c3030300f1
noncomputable def c2970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cffc3333cbcf230cfc3f
noncomputable def c2970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2970tl c2970tr
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2970t⟩
theorem c2970tl_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970tl.values = true := by
  decide +kernel
theorem c2970tr_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970tr.values = true := by
  decide +kernel
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2970tl c2970tr (by decide +kernel) c2970tl_closed c2970tr_closed
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 18690316477
noncomputable def c2971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc0d3337ccdf0c40f100c3c3030330f1
noncomputable def c2971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2971tl c2971tr
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2971t⟩
theorem c2971tl_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tl.values = true := by
  decide +kernel
theorem c2971tr_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tr.values = true := by
  decide +kernel
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2971tl c2971tr (by decide +kernel) c2971tl_closed c2971tr_closed
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 22530316477
noncomputable def c2972tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c4f0f1fcc30f031003c7f00c0cc30300c000c3f0303c030f30c
noncomputable def c2972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd33337c0cd3c337f0cd3f3c7fcf1033c43cf1cf3c4c0cd
noncomputable def c2972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2972tll c2972tlr
noncomputable def c2972trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc0333f03c8ccf2f33c8c032f00c8fccd0f3373ccdff334c0f2
noncomputable def c2972trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccffc33f0ccff333fcc0fc033fcccccf333fccccc33f
noncomputable def c2972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c2972trl c2972trr
noncomputable def c2972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c2972tl c2972tr
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2972t⟩
theorem c2972tll_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tll.values = true := by
  decide +kernel
theorem c2972tlr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tlr.values = true := by
  decide +kernel
theorem c2972tl_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2972tll c2972tlr (by decide +kernel) c2972tll_closed c2972tlr_closed
theorem c2972trl_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972trl.values = true := by
  decide +kernel
theorem c2972trr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972trr.values = true := by
  decide +kernel
theorem c2972tr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c2972trl c2972trr (by decide +kernel) c2972trl_closed c2972trr_closed
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c2972tl c2972tr (by decide +kernel) c2972tl_closed c2972tr_closed
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 25090316477
noncomputable def c2973tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x135b5ad54004dad6b55015a3756d34004bab6b5500136adad54000000328151d2000dc54002800050c00000000600e92800018051d20000a04004d6d5b45
noncomputable def c2973tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaeacdaac002bab6ab700016adaa9c00056d6aa700016b5aa9c00056d58970154375667c00056d54832a8e000120c0005ab148300016b5520caa3806eaa7
noncomputable def c2973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c2973tl c2973tr
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ad6adad6ad9d5b56d51baa01b80018000), (unpackWindows 5 3 5 0xaa51d2551c0028000), c2973t⟩
theorem c2973tl_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tl.values = true := by
  decide +kernel
theorem c2973tr_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tr.values = true := by
  decide +kernel
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c2973tl c2973tr (by decide +kernel) c2973tl_closed c2973tr_closed
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 821548477
noncomputable def c2974tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c2974tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc7fcc0f333cc3f33c31
noncomputable def c2974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2974tll c2974tlr
noncomputable def c2974trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ff7ffdc0c83fdffc4cfdf3f73fd
noncomputable def c2974trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c2974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2974trl c2974trr
noncomputable def c2974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2974tl c2974tr
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2974t⟩
theorem c2974tll_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tll.values = true := by
  decide +kernel
theorem c2974tlr_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tlr.values = true := by
  decide +kernel
theorem c2974tl_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2974tll c2974tlr (by decide +kernel) c2974tll_closed c2974tlr_closed
theorem c2974trl_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974trl.values = true := by
  decide +kernel
theorem c2974trr_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974trr.values = true := by
  decide +kernel
theorem c2974tr_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2974trl c2974trr (by decide +kernel) c2974trl_closed c2974trr_closed
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2974tl c2974tr (by decide +kernel) c2974tl_closed c2974tr_closed
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 25090356477
noncomputable def c2975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdc0c8cfdf3f4ffdf0c40f100c3c3030330f1
noncomputable def c2975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c2975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2975tl c2975tr
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2975t⟩
theorem c2975tl_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975tl.values = true := by
  decide +kernel
theorem c2975tr_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975tr.values = true := by
  decide +kernel
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2975tl c2975tr (by decide +kernel) c2975tl_closed c2975tr_closed
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 773572477
noncomputable def c2976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31cf30fccff30c0c00c3c3000303cc
noncomputable def c2976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0cec338032c3c4cfdf3f7032
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2976t⟩
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tl.values = true := by
  decide +kernel
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tr.values = true := by
  decide +kernel
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 776772477
noncomputable def c2977tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff003c30f000c0c30f0c03f0
noncomputable def c2977tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c7c3103c4fccf3303cccf33fcc
noncomputable def c2977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2977tll c2977tlr
noncomputable def c2977trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f403dcfc4ff1ffc40fd
noncomputable def c2977trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00e3ff7ffdc0c80ce
noncomputable def c2977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2977trl c2977trr
noncomputable def c2977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2977tl c2977tr
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2977t⟩
theorem c2977tll_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tll.values = true := by
  decide +kernel
theorem c2977tlr_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tlr.values = true := by
  decide +kernel
theorem c2977tl_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2977tll c2977tlr (by decide +kernel) c2977tll_closed c2977tlr_closed
theorem c2977trl_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977trl.values = true := by
  decide +kernel
theorem c2977trr_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977trr.values = true := by
  decide +kernel
theorem c2977tr_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2977trl c2977trr (by decide +kernel) c2977trl_closed c2977trr_closed
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2977tl c2977tr (by decide +kernel) c2977tl_closed c2977tr_closed
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 779972477
noncomputable def c2978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13f33fccf0c43cc00c3c3030333cc
noncomputable def c2978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0cec33b03233f7cfd00c800e
noncomputable def c2978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2978tl c2978tr
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2978t⟩
theorem c2978tl_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tl.values = true := by
  decide +kernel
theorem c2978tr_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tr.values = true := by
  decide +kernel
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2978tl c2978tr (by decide +kernel) c2978tl_closed c2978tr_closed
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 789572477
noncomputable def c2979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cc0c03033cc0ffc333f003fc33ff000fc03f30cfcc03330000c3f030cccc033f0
noncomputable def c2979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f3b303333338c03230338c3ce03ff40cfd333f40ff13c0c400f13c3f4cffd
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0xfcc3300), c2979t⟩
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tl.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tr.values = true := by
  decide +kernel
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 792772477
noncomputable def c2980tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c2980tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f0c4331ccc7fcc0f333cc3f30c31
noncomputable def c2980tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2980tll c2980tlr
noncomputable def c2980trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdffc4cfdf3f73f103c70f10fc4ff1
noncomputable def c2980trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00e3ff7ffdc0c80ce
noncomputable def c2980tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2980trl c2980trr
noncomputable def c2980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2980tl c2980tr
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2980t⟩
theorem c2980tll_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tll.values = true := by
  decide +kernel
theorem c2980tlr_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tlr.values = true := by
  decide +kernel
theorem c2980tl_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2980tll c2980tlr (by decide +kernel) c2980tll_closed c2980tlr_closed
theorem c2980trl_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980trl.values = true := by
  decide +kernel
theorem c2980trr_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980trr.values = true := by
  decide +kernel
theorem c2980tr_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2980trl c2980trr (by decide +kernel) c2980trl_closed c2980trr_closed
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2980tl c2980tr (by decide +kernel) c2980tl_closed c2980tr_closed
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 795972477
noncomputable def c2981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd03c7fccf0c70f1cf33ccc0f30c0c00c3c303330fcc
noncomputable def c2981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330cc0cec33bc33fccb3323ccbc32c0c8c320ccb00e
noncomputable def c2981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2981tl c2981tr
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2981t⟩
theorem c2981tl_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tl.values = true := by
  decide +kernel
theorem c2981tr_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tr.values = true := by
  decide +kernel
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2981tl c2981tr (by decide +kernel) c2981tl_closed c2981tr_closed
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 799172477
noncomputable def c2982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4fccff33c31f0303cc00c3c3030333cc
noncomputable def c2982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fcccc330ccf333c0c80cef3c4cfdf3f70ce
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2982t⟩
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tl.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tr.values = true := by
  decide +kernel
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 805572477
noncomputable def c2983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fec3fbcfdc3c4cfdc0cbc313f33fcc0f30030f0c0c0ccf300f1
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2983t⟩
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  decide +kernel
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 808772477
noncomputable def c2984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c73cc3f33fcc03330cc00c3c3030303cc
noncomputable def c2984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03e03fb0fe33f7cfd03c70f130f7032
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2984t⟩
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tl.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tr.values = true := by
  decide +kernel
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 811972477
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13f33fccf0c43cc00c3c3030333cc
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303fb0fe30cfc3233f7cfdc0c8c3e
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 821572477
noncomputable def c2986tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c2986tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7fccf0c73cc3333ccc0f30fcc
noncomputable def c2986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2986tll c2986tlr
noncomputable def c2986trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff7ff10fc73f13fc4cfd
noncomputable def c2986trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fefff7032c0fb0fe
noncomputable def c2986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2986trl c2986trr
noncomputable def c2986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2986tl c2986tr
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2986t⟩
theorem c2986tll_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tll.values = true := by
  decide +kernel
theorem c2986tlr_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tlr.values = true := by
  decide +kernel
theorem c2986tl_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2986tll c2986tlr (by decide +kernel) c2986tll_closed c2986tlr_closed
theorem c2986trl_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986trl.values = true := by
  decide +kernel
theorem c2986trr_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986trr.values = true := by
  decide +kernel
theorem c2986tr_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2986trl c2986trr (by decide +kernel) c2986trl_closed c2986trr_closed
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2986tl c2986tr (by decide +kernel) c2986tl_closed c2986tr_closed
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 824772477
noncomputable def c2987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c7fcccf30fccf0c4cccf330c0c00c3c30f0303cc
noncomputable def c2987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f8c33c0cb03e03fbff133f73f1f3c43f13fc7cfd
noncomputable def c2987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2987tl c2987tr
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2987t⟩
theorem c2987tl_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tl.values = true := by
  decide +kernel
theorem c2987tr_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tr.values = true := by
  decide +kernel
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2987tl c2987tr (by decide +kernel) c2987tl_closed c2987tr_closed
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 831172477
noncomputable def c2988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7fccf0c40f10f333cc00c3c303030fcc
noncomputable def c2988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcf0fef3f703203f8c33
noncomputable def c2988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2988tl c2988tr
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2988t⟩
theorem c2988tl_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tl.values = true := by
  decide +kernel
theorem c2988tr_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tr.values = true := by
  decide +kernel
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2988tl c2988tr (by decide +kernel) c2988tl_closed c2988tr_closed
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 773580477
noncomputable def c2989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc40f1ff33c31c3c43cc3333ccc3030030f0c000c0330fcc
noncomputable def c2989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330f3b3ce033800ec03b0ce00c8ffdfff43fd33f7cfdcff7032
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2989t⟩
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tl.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tr.values = true := by
  decide +kernel
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 776780477
noncomputable def c2990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c4031f0c70f13f30cccf333c3000c0c303033fcc
noncomputable def c2990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38c33c03bffdc0cb0cecff7cfd0ff70fd00f40fd33f4ffd
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2990t⟩
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tl.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tr.values = true := by
  decide +kernel
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 779980477
noncomputable def c2991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303333c31
noncomputable def c2991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38c33c33b00e03383cec0cbffd00cb3fdf3f43fd3ff400e
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2991t⟩
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tl.values = true := by
  decide +kernel
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tr.values = true := by
  decide +kernel
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 789580477
noncomputable def c2992tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb6631f40002cecfa4c000b67ce930002b18c7d0000ac63e930002d98fa4c00000000600e928000180000a0001430002becfa4c
noncomputable def c2992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e732810000000ca0400031f3281000167cca040588e7ba64000b3b31f40002d9f67d0016239d9f414748000281
noncomputable def c2992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736937936) c2992tll c2992tlr
noncomputable def c2992trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500003822a8e01cf694002cf798a9000b3b3e71400059f39950000c63e654000598f9950000fb3e6540550e7bc9d
noncomputable def c2992trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa380004830168fb3ed3805a4ecfb4e2c6801cedb805a59f663e016966318f805a3ecc63e01693b318f805a0e7663e
noncomputable def c2992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24211146302) c2992trl c2992trr
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1405662280085) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x39ec73b59f6b3e601ce767becfb31ec63e7663eccb318c6300018000), (unpackWindows 6 3 5 0x5880aa51d2551c0028000), c2992t⟩
theorem c2992tll_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tll.values = true := by
  decide +kernel
theorem c2992tlr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tlr.values = true := by
  decide +kernel
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736937936) c2992tll c2992tlr (by decide +kernel) c2992tll_closed c2992tlr_closed
theorem c2992trl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992trl.values = true := by
  decide +kernel
theorem c2992trr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992trr.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24211146302) c2992trl c2992trr (by decide +kernel) c2992trl_closed c2992trr_closed
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1405662280085) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 792780477
noncomputable def c2993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fcc40f1f0c7fcc30c4f31f330c0c3333cf000c3c30ffc0fcc
noncomputable def c2993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38c33c03bffdc0cb0cecff7cfd0ff7ff1cfc4ff133f4ffd
noncomputable def c2993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2993tl c2993tr
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2993t⟩
theorem c2993tl_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tl.values = true := by
  decide +kernel
theorem c2993tr_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tr.values = true := by
  decide +kernel
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2993tl c2993tr (by decide +kernel) c2993tl_closed c2993tr_closed
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 795980477
noncomputable def c2994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ff1f0f73f1c3c43f13fc7c313f33fcc3330030f0c0c0cf3300f1
noncomputable def c2994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfc33f3cf3cec03b0ce30ccf3230cbc32fff43fdcff4ffdc0cbf32
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2994t⟩
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tl.values = true := by
  decide +kernel
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tr.values = true := by
  decide +kernel
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 799180477
noncomputable def c2995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f1c3c7c3103c7cf13f30cccf330c0c00c3c30f033fcc
noncomputable def c2995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff3330cf0cecf3bc33c0c8ffdfff43fd33f7cfdcff700e
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2995t⟩
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tl.values = true := by
  decide +kernel
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tr.values = true := by
  decide +kernel
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 805580477
noncomputable def c2996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7c3103c43f13f30cccf333c3000c0c303033fcc
noncomputable def c2996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff4cfd03f70fdf3f4ffd
noncomputable def c2996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2996tl c2996tr
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2996t⟩
theorem c2996tl_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tl.values = true := by
  decide +kernel
theorem c2996tr_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tr.values = true := by
  decide +kernel
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2996tl c2996tr (by decide +kernel) c2996tl_closed c2996tr_closed
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 808780477
noncomputable def c2997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7c3103c43f1ff33ccc3f30c0c00c3c303330c31
noncomputable def c2997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c0fbffdc0cb0fecff7cfd0ff70fd30f40fd33f4ffd
noncomputable def c2997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2997tl c2997tr
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2997t⟩
theorem c2997tl_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tl.values = true := by
  decide +kernel
theorem c2997tr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tr.values = true := by
  decide +kernel
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2997tl c2997tr (by decide +kernel) c2997tl_closed c2997tr_closed
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 811980477
noncomputable def c2998tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4fccff30ccc00c3c303033ccc
noncomputable def c2998tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f4ff1c3c43f1cfc7ff1
noncomputable def c2998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2998tll c2998tlr
noncomputable def c2998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfffe30cf3fe33fbcfe3ffbc3ec0f8c3e30c8ffdfff7032f0cb0fe
noncomputable def c2998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2998tl c2998tr
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2998t⟩
theorem c2998tll_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tll.values = true := by
  decide +kernel
theorem c2998tlr_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tlr.values = true := by
  decide +kernel
theorem c2998tl_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2998tll c2998tlr (by decide +kernel) c2998tll_closed c2998tlr_closed
theorem c2998tr_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tr.values = true := by
  decide +kernel
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2998tl c2998tr (by decide +kernel) c2998tl_closed c2998tr_closed
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 821580477
noncomputable def c2999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f1ff33ccc3f33c313030ff0ffc0cf000c3c30f3c0ccc
noncomputable def c2999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c0fbffdc0cb0fecff7cfd0ff7ff1cfc4ff133f4ffd
noncomputable def c2999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2999tl c2999tr
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2999t⟩
theorem c2999tl_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tl.values = true := by
  decide +kernel
theorem c2999tr_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tr.values = true := by
  decide +kernel
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2999tl c2999tr (by decide +kernel) c2999tl_closed c2999tr_closed
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 824780477
noncomputable def c3000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f1c3c7c3103c4cf13f30cccf330c0c00c3c30f033fcc
noncomputable def c3000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff4cfd3fc7ff1f3f4ffd
noncomputable def c3000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3000tl c3000tr
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3000t⟩
theorem c3000tl_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tl.values = true := by
  decide +kernel
theorem c3000tr_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tr.values = true := by
  decide +kernel
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3000tl c3000tr (by decide +kernel) c3000tl_closed c3000tr_closed
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 831180477
noncomputable def c3001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303333c31
noncomputable def c3001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3fe30cfcf3c0fbffdc0cb3fdf3f43fd3ff70fe
noncomputable def c3001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3001tl c3001tr
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3001t⟩
theorem c3001tl_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001tl.values = true := by
  decide +kernel
theorem c3001tr_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001tr.values = true := by
  decide +kernel
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3001tl c3001tr (by decide +kernel) c3001tl_closed c3001tr_closed
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 773588477
noncomputable def c3002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c40cc00c3c3030330cc
noncomputable def c3002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383cef3f7032003b3ce
noncomputable def c3002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3002tl c3002tr
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3002t⟩
theorem c3002tl_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002tl.values = true := by
  decide +kernel
theorem c3002tr_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002tr.values = true := by
  decide +kernel
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3002tl c3002tr (by decide +kernel) c3002tl_closed c3002tr_closed
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 779988477
noncomputable def c3003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4cfdf3f7c3100c3c3030300f1
noncomputable def c3003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383ce00380cec33b3ce
noncomputable def c3003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3003tl c3003tr
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3003t⟩
theorem c3003tl_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003tl.values = true := by
  decide +kernel
theorem c3003tr_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003tr.values = true := by
  decide +kernel
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3003tl c3003tr (by decide +kernel) c3003tl_closed c3003tr_closed
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3005M : Machine 4 := unpackMachine4 808788477
noncomputable def c3005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8c33cffb0320ff8ffe33f40f1c3c4c0c00c3c30f0c7cfd
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3005t⟩
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005t.values = true := by
  decide +kernel
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 811988477
noncomputable def c3006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cfdf3f7c3100c3c3030300f1
noncomputable def c3006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333ffbffe30cc3fef0f8cfef3fb3fe
noncomputable def c3006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3006tl c3006tr
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3006t⟩
theorem c3006tl_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tl.values = true := by
  decide +kernel
theorem c3006tr_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tr.values = true := by
  decide +kernel
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3006tl c3006tr (by decide +kernel) c3006tl_closed c3006tr_closed
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 5890396477
noncomputable def c3007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c303033c31
noncomputable def c3007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf00ccc33003f0cf
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3007t⟩
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tl.values = true := by
  decide +kernel
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tr.values = true := by
  decide +kernel
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 8450396477
noncomputable def c3008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c400f103c330f0c33c30300c00c30000c000c3f030c0033030c
noncomputable def c3008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3f33cfcc0cc300f0c33c03f2c0fc8c0323c3f40032003c83033
noncomputable def c3008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c3008tl c3008tr
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3008t⟩
theorem c3008tl_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tl.values = true := by
  decide +kernel
theorem c3008tr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tr.values = true := by
  decide +kernel
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c3008tl c3008tr (by decide +kernel) c3008tl_closed c3008tr_closed
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 18690396477
noncomputable def c3009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cfdf3f7c3100c3c3030300f1
noncomputable def c3009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c3009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c3009tl c3009tr
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3009t⟩
theorem c3009tl_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tl.values = true := by
  decide +kernel
theorem c3009tr_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tr.values = true := by
  decide +kernel
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c3009tl c3009tr (by decide +kernel) c3009tl_closed c3009tr_closed
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 1032708477
noncomputable def c3010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c400d3f3003103c70cc0f30c0c00c0c3003333cc
noncomputable def c3010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3033b0ce30cf3323ccb032c3340320cc800e
noncomputable def c3010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3010tl c3010tr
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3010t⟩
theorem c3010tl_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tl.values = true := by
  decide +kernel
theorem c3010tr_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tr.values = true := by
  decide +kernel
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3010tl c3010tr (by decide +kernel) c3010tl_closed c3010tr_closed
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 1032716477
noncomputable def c3011tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32815530000e0571350e176d0c4de385d4d00550e176d055300000a040550009a1cc4d40026870002800050c000000006029828000180562600014300578e17534
noncomputable def c3011tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa801c2f8e6aa0070be39bd401c3178aa380004839a8e000120caaa0000c269aa80003098055000038256270bb5ea5eac00039c1c4d40000e08af50070c5e
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741267369) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c2e01c00018000), (unpackWindows 13 3 5 0x2a987ab13550aaa2b13c4de02bf1354dea2bd402a80028000), c3011t⟩
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tl.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tr.values = true := by
  decide +kernel
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741267369) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 1032772477
noncomputable def c3012tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c3012tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13f33fcc00c43ccc330cccf3333cc
noncomputable def c3012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3012tll c3012tlr
noncomputable def c3012trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff7ff10fc73f13fc403d
noncomputable def c3012trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00efff703200380ce
noncomputable def c3012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3012trl c3012trr
noncomputable def c3012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3012tl c3012tr
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3012t⟩
theorem c3012tll_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tll.values = true := by
  decide +kernel
theorem c3012tlr_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tlr.values = true := by
  decide +kernel
theorem c3012tl_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3012tll c3012tlr (by decide +kernel) c3012tll_closed c3012tlr_closed
theorem c3012trl_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012trl.values = true := by
  decide +kernel
theorem c3012trr_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012trr.values = true := by
  decide +kernel
theorem c3012tr_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3012trl c3012trr (by decide +kernel) c3012trl_closed c3012trr_closed
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3012tl c3012tr (by decide +kernel) c3012tl_closed c3012tr_closed
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 1032780477
noncomputable def c3013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f103330cc00c0c303030ccc
noncomputable def c3013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0c800ec0380fdcfc4ff1ffc70fd
noncomputable def c3013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3013tl c3013tr
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3013t⟩
theorem c3013tl_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013tl.values = true := by
  decide +kernel
theorem c3013tr_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013tr.values = true := by
  decide +kernel
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3013tl c3013tr (by decide +kernel) c3013tl_closed c3013tr_closed
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 1039044477
noncomputable def c3014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c330cccf330c0c00c00f0c3c00cc
noncomputable def c3014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33003b00e00cfff10fc73f13fc7032
noncomputable def c3014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3014tl c3014tr
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3014t⟩
theorem c3014tl_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014tl.values = true := by
  decide +kernel
theorem c3014tr_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014tr.values = true := by
  decide +kernel
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3014tl c3014tr (by decide +kernel) c3014tl_closed c3014tr_closed
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 1045444477
noncomputable def c3015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe30cfcf1c3c4cf1c0c80ccc330c0c00c3030f0300f1
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3015t⟩
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  decide +kernel
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 1048772477
noncomputable def c3016tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cc3fc3ff03033cf00fc3c3000c0c3033c33f0
noncomputable def c3016tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc703130c7c313f33fccf3303cccf30031
noncomputable def c3016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3016tll c3016tlr
noncomputable def c3016trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ff103f70fd0fc73f1fcc40f1c3c4ff1
noncomputable def c3016trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce30cc0cec3383cec0c800ecff4ffdfff700e
noncomputable def c3016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3016trl c3016trr
noncomputable def c3016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c3016tl c3016tr
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3016t⟩
theorem c3016tll_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tll.values = true := by
  decide +kernel
theorem c3016tlr_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tlr.values = true := by
  decide +kernel
theorem c3016tl_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3016tll c3016tlr (by decide +kernel) c3016tll_closed c3016tlr_closed
theorem c3016trl_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016trl.values = true := by
  decide +kernel
theorem c3016trr_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016trr.values = true := by
  decide +kernel
theorem c3016tr_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3016trl c3016trr (by decide +kernel) c3016trl_closed c3016trr_closed
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c3016tl c3016tr (by decide +kernel) c3016tl_closed c3016tr_closed
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 1048780477
noncomputable def c3017tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc30300ccc333cf000c0c30f0c3ff0
noncomputable def c3017tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4f31fcc70313f33fcc00c4c31
noncomputable def c3017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3017tll c3017tlr
noncomputable def c3017trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7ff10fc73f13fc40fd
noncomputable def c3017trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0cecf3800e3ff7ffdc0cb00e
noncomputable def c3017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3017trl c3017trr
noncomputable def c3017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3017tl c3017tr
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3017t⟩
theorem c3017tll_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tll.values = true := by
  decide +kernel
theorem c3017tlr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tlr.values = true := by
  decide +kernel
theorem c3017tl_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3017tll c3017tlr (by decide +kernel) c3017tll_closed c3017tlr_closed
theorem c3017trl_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017trl.values = true := by
  decide +kernel
theorem c3017trr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017trr.values = true := by
  decide +kernel
theorem c3017tr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3017trl c3017trr (by decide +kernel) c3017trl_closed c3017trr_closed
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3017tl c3017tr (by decide +kernel) c3017tl_closed c3017tr_closed
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 1055052477
noncomputable def c3018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc7cccc330ccc03c7cf030330f000c00f033c00cc
noncomputable def c3018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc033003b00ec0ccfcdff343cd3fc7ff1cf37032
noncomputable def c3018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3018tl c3018tr
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3018t⟩
theorem c3018tl_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tl.values = true := by
  decide +kernel
theorem c3018tr_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tr.values = true := by
  decide +kernel
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3018tl c3018tr (by decide +kernel) c3018tl_closed c3018tr_closed
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 1055060477
noncomputable def c3019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc40313333ccc03c40ccf3c0c0cc3c003030c00f033c30cc
noncomputable def c3019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33c03b03200380333f343cdcf340cdffc400dc337fcd
noncomputable def c3019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3019tl c3019tr
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3019t⟩
theorem c3019tl_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tl.values = true := by
  decide +kernel
theorem c3019tr_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tr.values = true := by
  decide +kernel
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3019tl c3019tr (by decide +kernel) c3019tl_closed c3019tr_closed
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 1055068477
noncomputable def c3020tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3303c0c00330c0cc033c03cf0000c000f00c3c0300c
noncomputable def c3020tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0038cc3230cc8000e00fc403cd0f330c3cc003c4c032
noncomputable def c3020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c3020tll c3020tlr
noncomputable def c3020trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00ce0333b0ccec0c38c30e0303b0c0e3303800ce
noncomputable def c3020trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3ccc333ccccf30f30f0cf3c330c0cf3033330cc0333
noncomputable def c3020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3020trl c3020trr
noncomputable def c3020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c3020tl c3020tr
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c3020t⟩
theorem c3020tll_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020tll.values = true := by
  decide +kernel
theorem c3020tlr_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020tlr.values = true := by
  decide +kernel
theorem c3020tl_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c3020tll c3020tlr (by decide +kernel) c3020tll_closed c3020tlr_closed
theorem c3020trl_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020trl.values = true := by
  decide +kernel
theorem c3020trr_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020trr.values = true := by
  decide +kernel
theorem c3020tr_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3020trl c3020trr (by decide +kernel) c3020trl_closed c3020trr_closed
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c3020tl c3020tr (by decide +kernel) c3020tl_closed c3020tr_closed
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 1055100477
noncomputable def c3021t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cf3033300c803cd03f37000e03cc4300c3033033f0000c030f00ffc000f1
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3021t⟩
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021t.values = true := by
  decide +kernel
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 1055108477
noncomputable def c3022tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3303c0c00330c0cc033c03cf0000c000f00c3c0300c
noncomputable def c3022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc8c032330c80f32003c403f10f3300fcc33f3003cd
noncomputable def c3022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c3022tll c3022tlr
noncomputable def c3022trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccf0e00f3b03cec3038cc0ec0038c00e0303b0f0e
noncomputable def c3022trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcccf33cfccc33f30f0cf3c330c0cf3033330cc0f33
noncomputable def c3022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3022trl c3022trr
noncomputable def c3022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c3022tl c3022tr
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c3022t⟩
theorem c3022tll_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tll.values = true := by
  decide +kernel
theorem c3022tlr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tlr.values = true := by
  decide +kernel
theorem c3022tl_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c3022tll c3022tlr (by decide +kernel) c3022tll_closed c3022tlr_closed
theorem c3022trl_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022trl.values = true := by
  decide +kernel
theorem c3022trr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022trr.values = true := by
  decide +kernel
theorem c3022tr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3022trl c3022trr (by decide +kernel) c3022trl_closed c3022trr_closed
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c3022tl c3022tr (by decide +kernel) c3022tl_closed c3022tr_closed
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 1055116477
noncomputable def c3023tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cc0c0303c0c003300cf0000c000f00c3c03cf0
noncomputable def c3023tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3200f34c032330c800f1333303ccc33f3003f1
noncomputable def c3023tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c3023tll c3023tlr
noncomputable def c3023trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3c38cf0ec0f3b0c0ec0038c00e03038cc0e
noncomputable def c3023trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f303ccccf33cfccc3c330c0cf3033330cf3c33
noncomputable def c3023tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3023trl c3023trr
noncomputable def c3023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c3023tl c3023tr
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c3023t⟩
theorem c3023tll_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023tll.values = true := by
  decide +kernel
theorem c3023tlr_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023tlr.values = true := by
  decide +kernel
theorem c3023tl_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c3023tll c3023tlr (by decide +kernel) c3023tll_closed c3023tlr_closed
theorem c3023trl_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023trl.values = true := by
  decide +kernel
theorem c3023trr_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023trr.values = true := by
  decide +kernel
theorem c3023tr_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3023trl c3023trr (by decide +kernel) c3023trl_closed c3023trr_closed
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c3023tl c3023tr (by decide +kernel) c3023tl_closed c3023tr_closed
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 1055132477
noncomputable def c3024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc7cccc330ccc03c7cf030330f000c00f033c00cc
noncomputable def c3024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc033003b00ec0ccffdfff43fd3fc7ff1cff7032
noncomputable def c3024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3024tl c3024tr
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3024t⟩
theorem c3024tl_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tl.values = true := by
  decide +kernel
theorem c3024tr_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tr.values = true := by
  decide +kernel
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3024tl c3024tr (by decide +kernel) c3024tl_closed c3024tr_closed
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 1055140477
noncomputable def c3025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc7c313333ccc03c40ccf3c0c0cc3c0030f0c00f033c30cc
noncomputable def c3025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33c03b03200380333ff43fdcff4cfdffc7c3df3f7ffd
noncomputable def c3025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3025tl c3025tr
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3025t⟩
theorem c3025tl_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025tl.values = true := by
  decide +kernel
theorem c3025tr_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025tr.values = true := by
  decide +kernel
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3025tl c3025tr (by decide +kernel) c3025tl_closed c3025tr_closed
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 1055172477
noncomputable def c3026tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc0f330c3cc03330c0cc0c330cccc0f0300ff00c03030f0000c000f00f3c000cc
noncomputable def c3026tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0e0303b0c0ec0038cf3200038c00e330c803fd300c803f10ff3000f103fc4c332
noncomputable def c3026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c3026tll c3026tlr
noncomputable def c3026trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03333f38003330f38cccec0f3b0fce30338cf0ec03380f0ec0c38c30ec3c3b0cce
noncomputable def c3026trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff3cf3cf33f3cfccccf330fccf30f30cccf3c3330ccccc33cc0cc0c330f0cf3333
noncomputable def c3026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c3026trl c3026trr
noncomputable def c3026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c3026tl c3026tr
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3026t⟩
theorem c3026tll_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tll.values = true := by
  decide +kernel
theorem c3026tlr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tlr.values = true := by
  decide +kernel
theorem c3026tl_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c3026tll c3026tlr (by decide +kernel) c3026tll_closed c3026tlr_closed
theorem c3026trl_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026trl.values = true := by
  decide +kernel
theorem c3026trr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026trr.values = true := by
  decide +kernel
theorem c3026tr_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c3026trl c3026trr (by decide +kernel) c3026trl_closed c3026trr_closed
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 2) c3026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c3026tl c3026tr (by decide +kernel) c3026tl_closed c3026tr_closed
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 1055180477
noncomputable def c3027tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc3333000cc3033030cc0f3c0300c000c000f00c3c03c0c
noncomputable def c3027tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xec0038c032330c8c33200fc40ff130f3033cc003c403fd
noncomputable def c3027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c3027tll c3027tlr
noncomputable def c3027trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccce000cf00ce3033b0cce00c3b030e0303b0c0e33038c30e
noncomputable def c3027trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f3cf3ccc3330cccf3333330cc3c330c0cf3033030cf3c33
noncomputable def c3027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3027trl c3027trr
noncomputable def c3027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c3027tl c3027tr
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c3027t⟩
theorem c3027tll_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tll.values = true := by
  decide +kernel
theorem c3027tlr_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tlr.values = true := by
  decide +kernel
theorem c3027tl_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c3027tll c3027tlr (by decide +kernel) c3027tll_closed c3027tlr_closed
theorem c3027trl_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027trl.values = true := by
  decide +kernel
theorem c3027trr_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027trr.values = true := by
  decide +kernel
theorem c3027tr_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3027trl c3027trr (by decide +kernel) c3027trl_closed c3027trr_closed
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 2) c3027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c3027tl c3027tr (by decide +kernel) c3027tl_closed c3027tr_closed
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 1055196477
noncomputable def c3028tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f30c3cc0cf30cccc0c3300ccc0f33000cc0c0303c0c0f3c00030003c030f003fc0c0cc
noncomputable def c3028tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ec3038cc0e30038000ec00380c0e30cc8c032330c80ff1003c403f100ff4cf32
noncomputable def c3028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c3028tll c3028tlr
noncomputable def c3028trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3033000ccc033c3f3b03ce30f38cfcec333b00ce3033b0f0e30c380f0e33c38ccce
noncomputable def c3028trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff3ccfcc0ff3cc3cc3f33cfccf3cf3cccccc3330cccc3c33030cccc33cf0cccf33
noncomputable def c3028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c3028trl c3028trr
noncomputable def c3028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c3028tl c3028tr
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3028t⟩
theorem c3028tll_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tll.values = true := by
  decide +kernel
theorem c3028tlr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tlr.values = true := by
  decide +kernel
theorem c3028tl_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c3028tll c3028tlr (by decide +kernel) c3028tll_closed c3028tlr_closed
theorem c3028trl_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028trl.values = true := by
  decide +kernel
theorem c3028trr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028trr.values = true := by
  decide +kernel
theorem c3028tr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c3028trl c3028trr (by decide +kernel) c3028trl_closed c3028trr_closed
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c3028tl c3028tr (by decide +kernel) c3028tl_closed c3028tr_closed
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 1061508477
noncomputable def c3029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103373cc3f300f103330cc00c0c3030303cc
noncomputable def c3029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fe30cccf33cc803ec0c8332ccc80fe
noncomputable def c3029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3029tl c3029tr
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3029t⟩
theorem c3029tl_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tl.values = true := by
  decide +kernel
theorem c3029tr_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tr.values = true := by
  decide +kernel
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3029tl c3029tr (by decide +kernel) c3029tl_closed c3029tr_closed
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 1061516477
noncomputable def c3030tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaade1edac82ab6000eb800550009b1c000b5c3d430000570f814000a3c3daa0002800050c000ad92543000036491800000000060156d800018000015c3c6000028f0f50c
noncomputable def c3030tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1248ca0400061e32812ab75ad6b8010dd6b5ae00000000ca0410d8eb5ae02ab6dad6b8010dbdb5ae0043601d6b80aadbdb5ae02ab63ad6b8010db6b5ae0
noncomputable def c3030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733768800992) c3030tll c3030tlr
noncomputable def c3030trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x553db2da6015401e36f8055000038201555ad71b400856b5c6d2aac00036980080eb5c6d0154dad71b40553db5c6d2aac000f1b40550075c6d01543ad71b400836b5c6d
noncomputable def c3030trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15ae1f0c05500787db000a3ae1eac002b6b87ab000b5ae1eac00856b8dbe2a8e000120c00836b8dbe00203ae36f805536b8dbe01555ae36f80003db2483
noncomputable def c3030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22832451006) c3030trl c3030trr
noncomputable def c3030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102684949) c3030tl c3030tr
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xad70dae075c0078ad6adad475abdb500eaf6cab878f0fc3dad9240018000), (unpackWindows 5 3 5 0x1556002002a80028000), c3030t⟩
theorem c3030tll_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tll.values = true := by
  decide +kernel
theorem c3030tlr_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tlr.values = true := by
  decide +kernel
theorem c3030tl_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733768800992) c3030tll c3030tlr (by decide +kernel) c3030tll_closed c3030tlr_closed
theorem c3030trl_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030trl.values = true := by
  decide +kernel
theorem c3030trr_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030trr.values = true := by
  decide +kernel
theorem c3030tr_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22832451006) c3030trl c3030trr (by decide +kernel) c3030trl_closed c3030trr_closed
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102684949) c3030tl c3030tr (by decide +kernel) c3030tl_closed c3030tr_closed
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 1061572477
noncomputable def c3031tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ff030333f000c0c300fc0ff0
noncomputable def c3031tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc3333ccc0f30fcc
noncomputable def c3031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c3031tll c3031tlr
noncomputable def c3031trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40fdcfc4ff1ffc70fd
noncomputable def c3031trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fec0c803ec0fb0fe
noncomputable def c3031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3031trl c3031trr
noncomputable def c3031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3031tl c3031tr
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3031t⟩
theorem c3031tll_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tll.values = true := by
  decide +kernel
theorem c3031tlr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tlr.values = true := by
  decide +kernel
theorem c3031tl_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c3031tll c3031tlr (by decide +kernel) c3031tll_closed c3031tlr_closed
theorem c3031trl_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031trl.values = true := by
  decide +kernel
theorem c3031trr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031trr.values = true := by
  decide +kernel
theorem c3031tr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3031trl c3031trr (by decide +kernel) c3031trl_closed c3031trr_closed
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3031tl c3031tr (by decide +kernel) c3031tl_closed c3031tr_closed
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 1061580477
noncomputable def c3032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c40cc00c0c3030330cc
noncomputable def c3032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0c803ec0f80fdcfc4ff1ffc70fd
noncomputable def c3032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3032tl c3032tr
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3032t⟩
theorem c3032tl_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tl.values = true := by
  decide +kernel
theorem c3032tr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tr.values = true := by
  decide +kernel
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3032tl c3032tr (by decide +kernel) c3032tl_closed c3032tr_closed
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 1061596477
noncomputable def c3033tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x50dd44f2800014f4c92830014a0002581c7972800096070000500000a0c0000000000c00a6210000030000000f4c90c00d79700000a0c
noncomputable def c3033tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d44f4c5400000000c501000013243140452a17513d44c2a150f75168d1a8543dd45a348543400dd791146a17513d474
noncomputable def c3033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 237043772051240) c3033tll c3033tlr
noncomputable def c3033trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2a150375134f97298000021260052913d38499e5ca0000070214a600003761572980000dd850052800001c08529800002126
noncomputable def c3033trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x8543513dd45ec014a003751637972800dd458d7287000009038546913dd8519435e0000d77614a1c0000240c000044f4c903
noncomputable def c3033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 466553939447102) c3033trl c3033trr
noncomputable def c3033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355547946933597) c3033tl c3033tr
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x44f7400dd44f4c37517513cf4c90000c0000), (unpackWindows 14 3 6 0x51a8452a150d7a151a5ca60529835e5da8542a152150d79728014a000140000), c3033t⟩
theorem c3033tll_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033tll.values = true := by
  decide +kernel
theorem c3033tlr_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033tlr.values = true := by
  decide +kernel
theorem c3033tl_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 237043772051240) c3033tll c3033tlr (by decide +kernel) c3033tll_closed c3033tlr_closed
theorem c3033trl_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033trl.values = true := by
  decide +kernel
theorem c3033trr_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033trr.values = true := by
  decide +kernel
theorem c3033tr_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 466553939447102) c3033trl c3033trr (by decide +kernel) c3033trl_closed c3033trr_closed
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355547946933597) c3033tl c3033tr (by decide +kernel) c3033tl_closed c3033tr_closed
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 1064708477
noncomputable def c3034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f1f0300cc00c3c3030330cc
noncomputable def c3034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33ccf8f3efcf803e3337ccdc0c833e
noncomputable def c3034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3034tl c3034tr
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3034t⟩
theorem c3034tl_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tl.values = true := by
  decide +kernel
theorem c3034tr_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tr.values = true := by
  decide +kernel
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3034tl c3034tr (by decide +kernel) c3034tl_closed c3034tr_closed
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 1064772477
noncomputable def c3035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03e03f8cfdc3c4c3dc0c8c310f333cc0330030f0c0c0cc3300f1
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3035t⟩
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  decide +kernel
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 1064780477
noncomputable def c3036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c7fcc30c70f1f3330cc3330c0c00c3c300330fcc
noncomputable def c3036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3fb3fe00fbffdc0cb03ecff7cfd0ff70fd30f40fd33f4ffd
noncomputable def c3036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3036tl c3036tr
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3036t⟩
theorem c3036tl_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tl.values = true := by
  decide +kernel
theorem c3036tr_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tr.values = true := by
  decide +kernel
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3036tl c3036tr (by decide +kernel) c3036tl_closed c3036tr_closed
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 1064788477
noncomputable def c3037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c3300f8cfdc0c83fe03c70cc30c4c0c00c3c3003330f1
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3037t⟩
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  decide +kernel
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 1077452477
noncomputable def c3038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c3038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30cffcdc0c803e0f373cdcfc4ff1ffc4fcd
noncomputable def c3038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3038tl c3038tr
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3038t⟩
theorem c3038tl_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tl.values = true := by
  decide +kernel
theorem c3038tr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tr.values = true := by
  decide +kernel
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3038tl c3038tr (by decide +kernel) c3038tl_closed c3038tr_closed
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 1077460477
noncomputable def c3039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f1f3330cc33300313030cf0f3c00f000c0c30c3c00cc
noncomputable def c3039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33c0c8fcdff3403e0f340cdc337ff1cfc4ff100373cd
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3039t⟩
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tl.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tr.values = true := by
  decide +kernel
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 1077468477
noncomputable def c3040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c3040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff30ccc30300ccc333ccc
noncomputable def c3040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3040tll c3040tlr
noncomputable def c3040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3fecff80fe00fb03ec3fbfcdcf34fcdffc43f1cfc4ff10f37032
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3040t⟩
theorem c3040tll_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tll.values = true := by
  decide +kernel
theorem c3040tlr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tlr.values = true := by
  decide +kernel
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3040tll c3040tlr (by decide +kernel) c3040tll_closed c3040tlr_closed
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tr.values = true := by
  decide +kernel
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 1077500477
noncomputable def c3041tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3300c31303303ff00c030f0cc3f3c0f0f00f3c0c0f0000c03f300c3c033f0
noncomputable def c3041tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3ecc0cf003e03f34c032f00f80ccd00f3433f103cc400f103c3433cd
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c3041t⟩
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041tl.values = true := by
  decide +kernel
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041tr.values = true := by
  decide +kernel
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 2) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 1077508477
noncomputable def c3042tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0fcf00cfc00ff03c3c00cf0000c0c0f00c3c03cf0
noncomputable def c3042tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc40fcc0ff3000f10f330fccc3033030cc3c33033cc
noncomputable def c3042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c3042tll c3042tlr
noncomputable def c3042trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfb003e300fbc03e03f34c03203fc403cd0cf340f32
noncomputable def c3042trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcccffecc0cc33f300ff8c3fef3cf8c0fe333f80ffe
noncomputable def c3042tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c3042trl c3042trr
noncomputable def c3042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3042tl c3042tr
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c3042t⟩
theorem c3042tll_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042tll.values = true := by
  decide +kernel
theorem c3042tlr_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042tlr.values = true := by
  decide +kernel
theorem c3042tl_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c3042tll c3042tlr (by decide +kernel) c3042tll_closed c3042tlr_closed
theorem c3042trl_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042trl.values = true := by
  decide +kernel
theorem c3042trr_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042trr.values = true := by
  decide +kernel
theorem c3042tr_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c3042trl c3042trr (by decide +kernel) c3042trl_closed c3042trr_closed
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 2) c3042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3042tl c3042tr (by decide +kernel) c3042tl_closed c3042tr_closed
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 1077532477
noncomputable def c3043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c3043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30cfffdc0c803e0ff73fdcfc4ff1ffc4ffd
noncomputable def c3043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3043tl c3043tr
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3043t⟩
theorem c3043tl_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tl.values = true := by
  decide +kernel
theorem c3043tr_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tr.values = true := by
  decide +kernel
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3043tl c3043tr (by decide +kernel) c3043tl_closed c3043tr_closed
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 1077540477
noncomputable def c3044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f1f3330cc3333c313030cf0f3c00f000c3c30c3c00cc
noncomputable def c3044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33c0c8ffdfff403e0ff4cfdf3f7ff1cfc4ff1f0f73fd
noncomputable def c3044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3044tl c3044tr
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3044t⟩
theorem c3044tl_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tl.values = true := by
  decide +kernel
theorem c3044tr_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tr.values = true := by
  decide +kernel
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3044tl c3044tr (by decide +kernel) c3044tl_closed c3044tr_closed
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 1077548477
noncomputable def c3045tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c3045tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43ccc330cccf3333cc
noncomputable def c3045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3045tll c3045tlr
noncomputable def c3045trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3ff7ffdc0c83fdcfc4ff1ffc73fd
noncomputable def c3045trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c3045tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3045trl c3045trr
noncomputable def c3045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3045tl c3045tr
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3045t⟩
theorem c3045tll_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tll.values = true := by
  decide +kernel
theorem c3045tlr_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tlr.values = true := by
  decide +kernel
theorem c3045tl_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3045tll c3045tlr (by decide +kernel) c3045tll_closed c3045tlr_closed
theorem c3045trl_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045trl.values = true := by
  decide +kernel
theorem c3045trr_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045trr.values = true := by
  decide +kernel
theorem c3045tr_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3045trl c3045trr (by decide +kernel) c3045trl_closed c3045trr_closed
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3045tl c3045tr (by decide +kernel) c3045tl_closed c3045tr_closed
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 1077572477
noncomputable def c3046tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c3046tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff333cc3f33ccc03330cc33303cc
noncomputable def c3046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c3046tll c3046tlr
noncomputable def c3046trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4ff1c3c43f1cfc7ff1
noncomputable def c3046trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fec0c803ec0fb0fe
noncomputable def c3046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3046trl c3046trr
noncomputable def c3046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3046tl c3046tr
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3046t⟩
theorem c3046tll_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tll.values = true := by
  decide +kernel
theorem c3046tlr_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tlr.values = true := by
  decide +kernel
theorem c3046tl_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c3046tll c3046tlr (by decide +kernel) c3046tll_closed c3046tlr_closed
theorem c3046trl_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046trl.values = true := by
  decide +kernel
theorem c3046trr_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046trr.values = true := by
  decide +kernel
theorem c3046tr_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3046trl c3046trr (by decide +kernel) c3046trl_closed c3046trr_closed
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3046tl c3046tr (by decide +kernel) c3046tl_closed c3046tr_closed
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 1077580477
noncomputable def c3047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13f33fcc33300ccc333cccffc3cf03fc30f000c00f033c0c0c
noncomputable def c3047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c0fb03200fb0fe3ff43fdcff4ff10fc73f1ffc7ffd
noncomputable def c3047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3047tl c3047tr
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3047t⟩
theorem c3047tl_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047tl.values = true := by
  decide +kernel
theorem c3047tr_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047tr.values = true := by
  decide +kernel
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3047tl c3047tr (by decide +kernel) c3047tl_closed c3047tr_closed
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 12603844477
noncomputable def c3048tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2303c800f100fc4c03200330c0cc000c000f00c03030cc
noncomputable def c3048tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300f3c03c000f3003c300f000cc3033000fb003e300fb3033
noncomputable def c3048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3048tl c3048tr
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c3048t⟩
theorem c3048tl_closed : every (GhostNGram.checkLocal c3048M c3048S 2) c3048tl.values = true := by
  decide +kernel
theorem c3048tr_closed : every (GhostNGram.checkLocal c3048M c3048S 2) c3048tr.values = true := by
  decide +kernel
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 2) c3048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3048tl c3048tr (by decide +kernel) c3048tl_closed c3048tr_closed
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 25403844477
noncomputable def c3049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003e03fc83ff2303c80ff1300c833f20ff3033cc03f30300c000c00ff03033000f1
noncomputable def c3049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff03ffc3fff0cffcc0ff3c3fcf3ff03fcf30330cfcc0ffe00ff8c3fe33ffb303f
noncomputable def c3049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c3049tl c3049tr
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3049t⟩
theorem c3049tl_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049tl.values = true := by
  decide +kernel
theorem c3049tr_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049tr.values = true := by
  decide +kernel
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c3049tl c3049tr (by decide +kernel) c3049tl_closed c3049tr_closed
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 1087052477
noncomputable def c3050tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc3fc3ff000c03f0cfc0c0c
noncomputable def c3050tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c3050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3050tll c3050tlr
noncomputable def c3050trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0f80fec3fb032cf34fcdff3403e
noncomputable def c3050trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c3050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3050trl c3050trr
noncomputable def c3050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3050tl c3050tr
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3050t⟩
theorem c3050tll_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tll.values = true := by
  decide +kernel
theorem c3050tlr_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tlr.values = true := by
  decide +kernel
theorem c3050tl_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3050tll c3050tlr (by decide +kernel) c3050tll_closed c3050tlr_closed
theorem c3050trl_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050trl.values = true := by
  decide +kernel
theorem c3050trr_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050trr.values = true := by
  decide +kernel
theorem c3050tr_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3050trl c3050trr (by decide +kernel) c3050trl_closed c3050trr_closed
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3050tl c3050tr (by decide +kernel) c3050tl_closed c3050tr_closed
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 1087060477
noncomputable def c3051tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330c0c03330cccfc0ff000c0c300fc3ff0
noncomputable def c3051tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff100c40f1cf30fccff330f1
noncomputable def c3051tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3051tll c3051tlr
noncomputable def c3051trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3fb03200fb03ecf34fcd03370cd0f37fcd
noncomputable def c3051trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf3cff8c3303cfcf3
noncomputable def c3051tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3051trl c3051trr
noncomputable def c3051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3051tl c3051tr
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3051t⟩
theorem c3051tll_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051tll.values = true := by
  decide +kernel
theorem c3051tlr_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051tlr.values = true := by
  decide +kernel
theorem c3051tl_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3051tll c3051tlr (by decide +kernel) c3051tll_closed c3051tlr_closed
theorem c3051trl_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051trl.values = true := by
  decide +kernel
theorem c3051trr_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051trr.values = true := by
  decide +kernel
theorem c3051tr_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3051trl c3051trr (by decide +kernel) c3051trl_closed c3051trr_closed
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3051tl c3051tr (by decide +kernel) c3051tl_closed c3051tr_closed
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 1087068477
noncomputable def c3052tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc3fc3ff000c03f0cfc0c0c
noncomputable def c3052tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c3052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3052tll c3052tlr
noncomputable def c3052trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0f80fec3fb032cf34fcdff3403e
noncomputable def c3052trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c3052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3052trl c3052trr
noncomputable def c3052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3052tl c3052tr
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3052t⟩
theorem c3052tll_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tll.values = true := by
  decide +kernel
theorem c3052tlr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tlr.values = true := by
  decide +kernel
theorem c3052tl_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3052tll c3052tlr (by decide +kernel) c3052tll_closed c3052tlr_closed
theorem c3052trl_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052trl.values = true := by
  decide +kernel
theorem c3052trr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052trr.values = true := by
  decide +kernel
theorem c3052tr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3052trl c3052trr (by decide +kernel) c3052trl_closed c3052trr_closed
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3052tl c3052tr (by decide +kernel) c3052tl_closed c3052tr_closed
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 1087100477
noncomputable def c3053t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0ccc0f303f34c032c00f8c0cc03cc43ff0000c033f00c03000f1
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3053t⟩
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 2) c3053t.values = true := by
  decide +kernel
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 1087108477
noncomputable def c3054tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34c0320ff3000f103fc4c0cc0cf300ff0000c033f00c0300fcc
noncomputable def c3054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcf3033303cc33f330ff80ffec00f8c0fe00ff8cffe
noncomputable def c3054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c3054tl c3054tr
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3054t⟩
theorem c3054tl_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tl.values = true := by
  decide +kernel
theorem c3054tr_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tr.values = true := by
  decide +kernel
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c3054tl c3054tr (by decide +kernel) c3054tl_closed c3054tr_closed
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 1087116477
noncomputable def c3055tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3033030cc0f3300ff0000c00cf00cfc0300c
noncomputable def c3055tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f80fcd300c803f103f303fcc003c40ff1
noncomputable def c3055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c3055tll c3055tlr
noncomputable def c3055trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffe00ff8c3fe03ff80cfe33cf800fe303f8ccfe
noncomputable def c3055trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc3cf303cccc0f30c3cc03f3
noncomputable def c3055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c3055trl c3055trr
noncomputable def c3055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c3055tl c3055tr
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3055t⟩
theorem c3055tll_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tll.values = true := by
  decide +kernel
theorem c3055tlr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tlr.values = true := by
  decide +kernel
theorem c3055tl_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c3055tll c3055tlr (by decide +kernel) c3055tll_closed c3055tlr_closed
theorem c3055trl_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055trl.values = true := by
  decide +kernel
theorem c3055trr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055trr.values = true := by
  decide +kernel
theorem c3055tr_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c3055trl c3055trr (by decide +kernel) c3055trl_closed c3055trr_closed
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 2) c3055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c3055tl c3055tr (by decide +kernel) c3055tl_closed c3055tr_closed
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 1087132477
noncomputable def c3056tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc3fc3ff000c03f0cfc0c0c
noncomputable def c3056tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c3056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3056tll c3056tlr
noncomputable def c3056trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0f80fec3fb032cff4ffdfff403e
noncomputable def c3056trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c3056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3056trl c3056trr
noncomputable def c3056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3056tl c3056tr
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3056t⟩
theorem c3056tll_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tll.values = true := by
  decide +kernel
theorem c3056tlr_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tlr.values = true := by
  decide +kernel
theorem c3056tl_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3056tll c3056tlr (by decide +kernel) c3056tll_closed c3056tlr_closed
theorem c3056trl_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056trl.values = true := by
  decide +kernel
theorem c3056trr_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056trr.values = true := by
  decide +kernel
theorem c3056tr_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3056trl c3056trr (by decide +kernel) c3056trl_closed c3056trr_closed
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3056tl c3056tr (by decide +kernel) c3056tl_closed c3056tr_closed
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 1087140477
noncomputable def c3057tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330c0c03330cccfc0ff000c3c300fc3ff0
noncomputable def c3057tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1f0c40f1cf30fccff330f1
noncomputable def c3057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3057tll c3057tlr
noncomputable def c3057trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3fb03200fb03ecff4ffd33f7cfd0ff7ffd
noncomputable def c3057trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf3cff8c3303cfcf3
noncomputable def c3057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3057trl c3057trr
noncomputable def c3057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3057tl c3057tr
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3057t⟩
theorem c3057tll_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tll.values = true := by
  decide +kernel
theorem c3057tlr_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tlr.values = true := by
  decide +kernel
theorem c3057tl_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3057tll c3057tlr (by decide +kernel) c3057tll_closed c3057tlr_closed
theorem c3057trl_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057trl.values = true := by
  decide +kernel
theorem c3057trr_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057trr.values = true := by
  decide +kernel
theorem c3057tr_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3057trl c3057trr (by decide +kernel) c3057trl_closed c3057trr_closed
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3057tl c3057tr (by decide +kernel) c3057tl_closed c3057tr_closed
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 1087172477
noncomputable def c3058tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc3fc3ff000c03f0cfc0c0c
noncomputable def c3058tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c3058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3058tll c3058tlr
noncomputable def c3058trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0f80fec3fb032cff4ffdfff403e
noncomputable def c3058trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c3058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3058trl c3058trr
noncomputable def c3058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3058tl c3058tr
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3058t⟩
theorem c3058tll_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tll.values = true := by
  decide +kernel
theorem c3058tlr_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tlr.values = true := by
  decide +kernel
theorem c3058tl_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3058tll c3058tlr (by decide +kernel) c3058tll_closed c3058tlr_closed
theorem c3058trl_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058trl.values = true := by
  decide +kernel
theorem c3058trr_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058trr.values = true := by
  decide +kernel
theorem c3058tr_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3058trl c3058trr (by decide +kernel) c3058trl_closed c3058trr_closed
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3058tl c3058tr (by decide +kernel) c3058tl_closed c3058tr_closed
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 1087180477
noncomputable def c3059tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3300ccc330ccc3fc3ff000c03f0cfc0c0c
noncomputable def c3059tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c3059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3059tll c3059tlr
noncomputable def c3059trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec0f80fec3fb032cff4ffdfff403e
noncomputable def c3059trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cc0f3c3cfcf3
noncomputable def c3059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3059trl c3059trr
noncomputable def c3059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3059tl c3059tr
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3059t⟩
theorem c3059tll_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tll.values = true := by
  decide +kernel
theorem c3059tlr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tlr.values = true := by
  decide +kernel
theorem c3059tl_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3059tll c3059tlr (by decide +kernel) c3059tll_closed c3059tlr_closed
theorem c3059trl_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059trl.values = true := by
  decide +kernel
theorem c3059trr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059trr.values = true := by
  decide +kernel
theorem c3059tr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3059trl c3059trr (by decide +kernel) c3059trl_closed c3059trr_closed
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3059tl c3059tr (by decide +kernel) c3059tl_closed c3059tr_closed
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 1087196477
noncomputable def c3060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff103ff40fcc0ff3000f10c030c0cc000c033f003fc033cc
noncomputable def c3060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcf3033303cc33f330ff80ffec00f8c0fe00ff8cffe
noncomputable def c3060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3060tl c3060tr
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3060t⟩
theorem c3060tl_closed : every (GhostNGram.checkLocal c3060M c3060S 2) c3060tl.values = true := by
  decide +kernel
theorem c3060tr_closed : every (GhostNGram.checkLocal c3060M c3060S 2) c3060tr.values = true := by
  decide +kernel
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 2) c3060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3060tl c3060tr (by decide +kernel) c3060tl_closed c3060tr_closed
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 1141468477
noncomputable def c3061tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c3061tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4fcc3030cccf333fcc
noncomputable def c3061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3061tll c3061tlr
noncomputable def c3061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3fecff80fe00fb03ec3fbfcdcf34fcdc334ff1ffc40cd0f37032
noncomputable def c3061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3061tl c3061tr
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3061t⟩
theorem c3061tll_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tll.values = true := by
  decide +kernel
theorem c3061tlr_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tlr.values = true := by
  decide +kernel
theorem c3061tl_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3061tll c3061tlr (by decide +kernel) c3061tll_closed c3061tlr_closed
theorem c3061tr_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tr.values = true := by
  decide +kernel
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3061tl c3061tr (by decide +kernel) c3061tl_closed c3061tr_closed
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 1151068477
noncomputable def c3062tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc00c0c0c3330fcc
noncomputable def c3062tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cdcfc4ff1ffc70cd
noncomputable def c3062tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3062tll c3062tlr
noncomputable def c3062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3c3cccf30fccc330ffb3fe03fb03200fb03ec3f80f3
noncomputable def c3062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3062tl c3062tr
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3062t⟩
theorem c3062tll_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tll.values = true := by
  decide +kernel
theorem c3062tlr_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tlr.values = true := by
  decide +kernel
theorem c3062tl_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3062tll c3062tlr (by decide +kernel) c3062tll_closed c3062tlr_closed
theorem c3062tr_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tr.values = true := by
  decide +kernel
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3062tl c3062tr (by decide +kernel) c3062tl_closed c3062tr_closed
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 3650292477
noncomputable def c3063tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c3063tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300fccc3cc0f2333cb303303334cccd033c4ccf130334c032
noncomputable def c3063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c3063tl c3063tr
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3063t⟩
theorem c3063tl_closed : every (GhostNGram.checkLocal c3063M c3063S 2) c3063tl.values = true := by
  decide +kernel
theorem c3063tr_closed : every (GhostNGram.checkLocal c3063M c3063S 2) c3063tr.values = true := by
  decide +kernel
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 2) c3063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c3063tl c3063tr (by decide +kernel) c3063tl_closed c3063tr_closed
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 4930292477
noncomputable def c3064tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c4330c003c73330000c003300ccc0300c
noncomputable def c3064tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f3033cc03cc0f203334cccd300c8ccf2
noncomputable def c3064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3064tl c3064tr
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3064t⟩
theorem c3064tl_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tl.values = true := by
  decide +kernel
theorem c3064tr_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tr.values = true := by
  decide +kernel
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3064tl c3064tr (by decide +kernel) c3064tl_closed c3064tr_closed
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 8770292477
noncomputable def c3065tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c003300c3030f3000c0330ccc3f30
noncomputable def c3065tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf103340f1cc30f0cfc330f1
noncomputable def c3065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c3065tll c3065tlr
noncomputable def c3065trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20ccb33203c8032f3343cdcf37032
noncomputable def c3065trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cfc8c333cccff3
noncomputable def c3065tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3065trl c3065trr
noncomputable def c3065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3065tl c3065tr
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3065t⟩
theorem c3065tll_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tll.values = true := by
  decide +kernel
theorem c3065tlr_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tlr.values = true := by
  decide +kernel
theorem c3065tl_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c3065tll c3065tlr (by decide +kernel) c3065tll_closed c3065tlr_closed
theorem c3065trl_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065trl.values = true := by
  decide +kernel
theorem c3065trr_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065trr.values = true := by
  decide +kernel
theorem c3065tr_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3065trl c3065trr (by decide +kernel) c3065trl_closed c3065trr_closed
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3065tl c3065tr (by decide +kernel) c3065tl_closed c3065tr_closed
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 10050292477
noncomputable def c3066tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030f30fcc0c0cf0c033000c303030c3330
noncomputable def c3066tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc37cf1003700d03c70f1cc30f0cfc30cf1
noncomputable def c3066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c3066tll c3066tlr
noncomputable def c3066trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb032ccc80f2f3343cd03370cd33373cd
noncomputable def c3066trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cfc8c333cccff3
noncomputable def c3066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3066trl c3066trr
noncomputable def c3066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c3066tl c3066tr
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3066t⟩
theorem c3066tll_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tll.values = true := by
  decide +kernel
theorem c3066tlr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tlr.values = true := by
  decide +kernel
theorem c3066tl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c3066tll c3066tlr (by decide +kernel) c3066tll_closed c3066tlr_closed
theorem c3066trl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066trl.values = true := by
  decide +kernel
theorem c3066trr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066trr.values = true := by
  decide +kernel
theorem c3066tr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3066trl c3066trr (by decide +kernel) c3066trl_closed c3066trr_closed
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c3066tl c3066tr (by decide +kernel) c3066tl_closed c3066tr_closed
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 12610292477
noncomputable def c3067tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33c0c0c3330c3cc3f3000c0330ccc0c0c
noncomputable def c3067tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdf3c40cd03c70f133c70cd
noncomputable def c3067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c3067tll c3067tlr
noncomputable def c3067trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf03330cfc330fcb3f2ccc80f2c3c8033
noncomputable def c3067trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfcc3cf0f333cc0f3fcc00fc03c30f
noncomputable def c3067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3067trl c3067trr
noncomputable def c3067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3067tl c3067tr
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3067t⟩
theorem c3067tll_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tll.values = true := by
  decide +kernel
theorem c3067tlr_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tlr.values = true := by
  decide +kernel
theorem c3067tl_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c3067tll c3067tlr (by decide +kernel) c3067tll_closed c3067tlr_closed
theorem c3067trl_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067trl.values = true := by
  decide +kernel
theorem c3067trr_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067trr.values = true := by
  decide +kernel
theorem c3067tr_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3067trl c3067trr (by decide +kernel) c3067trl_closed c3067trr_closed
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3067tl c3067tr (by decide +kernel) c3067tl_closed c3067tr_closed
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 15170292477
noncomputable def c3068tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc3c3300ccc30330000c0f03000cc0c330
noncomputable def c3068tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c30030cc0c30300cfccc0f0f03f3c0f00c
noncomputable def c3068tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c3068tlll c3068tllr
noncomputable def c3068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3c7ccf10f3c70cf1c03c40cf1333c7cf0cc3c30cf0cfcc30330cccc30f30c03c3000f1
noncomputable def c3068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c3068tll c3068tlr
noncomputable def c3068trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333340ccdc333430cdff3c4c0cdf033730cd
noncomputable def c3068trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cb33cd300cbfccd0f3373ccd3f33433cd
noncomputable def c3068trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c3068trll c3068trlr
noncomputable def c3068trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ff333f0c3ff303fcc0cc303f0ccfc03f2333cbccf2033cb00f2303cbc0f2c33cb03f2
noncomputable def c3068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c3068trl c3068trr
noncomputable def c3068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c3068tl c3068tr
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3068t⟩
theorem c3068tlll_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tlll.values = true := by
  decide +kernel
theorem c3068tllr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tllr.values = true := by
  decide +kernel
theorem c3068tll_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c3068tlll c3068tllr (by decide +kernel) c3068tlll_closed c3068tllr_closed
theorem c3068tlr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tlr.values = true := by
  decide +kernel
theorem c3068tl_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c3068tll c3068tlr (by decide +kernel) c3068tll_closed c3068tlr_closed
theorem c3068trll_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068trll.values = true := by
  decide +kernel
theorem c3068trlr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068trlr.values = true := by
  decide +kernel
theorem c3068trl_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c3068trll c3068trlr (by decide +kernel) c3068trll_closed c3068trlr_closed
theorem c3068trr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068trr.values = true := by
  decide +kernel
theorem c3068tr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c3068trl c3068trr (by decide +kernel) c3068trl_closed c3068trr_closed
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c3068tl c3068tr (by decide +kernel) c3068tl_closed c3068tr_closed
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 16450292477
noncomputable def c3069tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33030c0c030f330fccc3f00c0ccc0c330f0cc00330000c3f030c0cc33330
noncomputable def c3069tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c43cf1c33c4f0f1033c4ccf1003c7f30c3c0c7330cf0c30330c3cc3300f1
noncomputable def c3069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c3069tll c3069tlr
noncomputable def c3069trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f337fccd0f334cccdf33373ccd03334f0cdfc334c0cd3f3c7fcf1f03370ccd
noncomputable def c3069trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff333f0c0ffccf2cc0cf303fc33cbc0f2033cb00f2f00c800f2303c8ccf2
noncomputable def c3069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3069trl c3069trr
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3069t⟩
theorem c3069tll_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tll.values = true := by
  decide +kernel
theorem c3069tlr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tlr.values = true := by
  decide +kernel
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c3069tll c3069tlr (by decide +kernel) c3069tll_closed c3069tlr_closed
theorem c3069trl_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069trl.values = true := by
  decide +kernel
theorem c3069trr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069trr.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3069trl c3069trr (by decide +kernel) c3069trl_closed c3069trr_closed
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 17730292477
noncomputable def c3070tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c30c33c30c00c33f3300c033030ccccc3c3300ccc30330000c0033030cc0f330
noncomputable def c3070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cd30337c0cd3f3c43cf1cf3c7fcf1333c40cf1c33c400f13cc33f30cc03c7ccf1
noncomputable def c3070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c3070tll c3070tlr
noncomputable def c3070trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f2c03c8c0f2fc0c8c0323c0c800f23f3343ccdcf334cccd033370ccdf3337fccd
noncomputable def c3070trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccff333fcc0fff0330c0fff03fff3cbccf23f3cb0cf2fc3c80cf2333cb3033
noncomputable def c3070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c3070trl c3070trr
noncomputable def c3070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c3070tl c3070tr
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3070t⟩
theorem c3070tll_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tll.values = true := by
  decide +kernel
theorem c3070tlr_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tlr.values = true := by
  decide +kernel
theorem c3070tl_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c3070tll c3070tlr (by decide +kernel) c3070tll_closed c3070tlr_closed
theorem c3070trl_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070trl.values = true := by
  decide +kernel
theorem c3070trr_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070trr.values = true := by
  decide +kernel
theorem c3070tr_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c3070trl c3070trr (by decide +kernel) c3070trl_closed c3070trr_closed
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c3070tl c3070tr (by decide +kernel) c3070tl_closed c3070tr_closed
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 19010292477
noncomputable def c3071tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc33c0c0c3330c3cc3f3000c0330ccc0c0c
noncomputable def c3071tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cdc3c4cf1f3c4ccd
noncomputable def c3071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3071tll c3071tlr
noncomputable def c3071trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33c3c83f2c0cb33203cb3f2
noncomputable def c3071trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c3071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3071trl c3071trr
noncomputable def c3071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3071tl c3071tr
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3071t⟩
theorem c3071tll_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tll.values = true := by
  decide +kernel
theorem c3071tlr_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tlr.values = true := by
  decide +kernel
theorem c3071tl_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3071tll c3071tlr (by decide +kernel) c3071tll_closed c3071tlr_closed
theorem c3071trl_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071trl.values = true := by
  decide +kernel
theorem c3071trr_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071trr.values = true := by
  decide +kernel
theorem c3071tr_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3071trl c3071trr (by decide +kernel) c3071trl_closed c3071trr_closed
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3071tl c3071tr (by decide +kernel) c3071tl_closed c3071tr_closed
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 22850292477
noncomputable def c3072tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c0cf030f3000c0330ccc3f30
noncomputable def c3072tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cf103370f13c33f0c03c4cf1
noncomputable def c3072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3072tll c3072tlr
noncomputable def c3072trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f2c3cb032f3343cdcf37332
noncomputable def c3072trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fcff330ccf3333ccc3f
noncomputable def c3072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3072trl c3072trr
noncomputable def c3072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3072tl c3072tr
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3072t⟩
theorem c3072tll_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tll.values = true := by
  decide +kernel
theorem c3072tlr_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tlr.values = true := by
  decide +kernel
theorem c3072tl_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3072tll c3072tlr (by decide +kernel) c3072tll_closed c3072tlr_closed
theorem c3072trl_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072trl.values = true := by
  decide +kernel
theorem c3072trr_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072trr.values = true := by
  decide +kernel
theorem c3072tr_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3072trl c3072trr (by decide +kernel) c3072trl_closed c3072trr_closed
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3072tl c3072tr (by decide +kernel) c3072tl_closed c3072tr_closed
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3073M : Machine 4 := unpackMachine4 25410292477
noncomputable def c3073tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf2300c8c0f2033340cf1303340fcd0fc30300c0cc303330000c0033003cc000f1
noncomputable def c3073tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffccffccfffcf3ff30ff333fcc3ffcfcff303fcccfc33f333fcb30330ffccc0ff
noncomputable def c3073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c3073tl c3073tr
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3073t⟩
theorem c3073tl_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073tl.values = true := by
  decide +kernel
theorem c3073tr_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073tr.values = true := by
  decide +kernel
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c3073tl c3073tr (by decide +kernel) c3073tl_closed c3073tr_closed
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 1093508477
noncomputable def c3074tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc0330ccc0f3000c00c00f00fc0c0c
noncomputable def c3074tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cdc3c43f1cfc70cd
noncomputable def c3074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3074tll c3074tlr
noncomputable def c3074trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3b00e0c38f32c0c8332ccc800e
noncomputable def c3074trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c3383cecf38cf3
noncomputable def c3074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3074trl c3074trr
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3074t⟩
theorem c3074tll_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tll.values = true := by
  decide +kernel
theorem c3074tlr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tlr.values = true := by
  decide +kernel
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3074tll c3074tlr (by decide +kernel) c3074tll_closed c3074tlr_closed
theorem c3074trl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074trl.values = true := by
  decide +kernel
theorem c3074trr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074trr.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3074trl c3074trr (by decide +kernel) c3074trl_closed c3074trr_closed
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 1096708477
noncomputable def c3075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cd03343f100370cd03c4fcc00c4c0c00c0c3033330f1
noncomputable def c3075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3ce30cfcf3cc3b00e0c3b332c0c83323ccb0ce
noncomputable def c3075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3075tl c3075tr
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3075t⟩
theorem c3075tl_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tl.values = true := by
  decide +kernel
theorem c3075tr_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tr.values = true := by
  decide +kernel
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3075tl c3075tr (by decide +kernel) c3075tl_closed c3075tr_closed
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 1109508477
noncomputable def c3076tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8cc320cf34cfcd0ff3400f130334300c000c00c300f030cccd
noncomputable def c3076tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffccfff33f3cf33f33cfcf3c33cfccc0f0e33cc83f32cc0ccf0f3
noncomputable def c3076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c3076tl c3076tr
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c3076t⟩
theorem c3076tl_closed : every (GhostNGram.checkLocal c3076M c3076S 2) c3076tl.values = true := by
  decide +kernel
theorem c3076tr_closed : every (GhostNGram.checkLocal c3076M c3076S 2) c3076tr.values = true := by
  decide +kernel
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 2) c3076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c3076tl c3076tr (by decide +kernel) c3076tl_closed c3076tr_closed
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 1119108477
noncomputable def c3077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8333233f343fcd300c8c0cd333343c0c000c0300c003c433cd
noncomputable def c3077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffccfff33f3cf33f33cfcf3c33cfccf30330fcc80f0e030ccf0f3
noncomputable def c3077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c3077tl c3077tr
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c3077t⟩
theorem c3077tl_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tl.values = true := by
  decide +kernel
theorem c3077tr_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tr.values = true := by
  decide +kernel
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c3077tl c3077tr (by decide +kernel) c3077tl_closed c3077tr_closed
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 1128708477
noncomputable def c3078tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f1f033ccc00c3c303033fcc
noncomputable def c3078tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cd3fc7ff130370cd
noncomputable def c3078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3078tll c3078tlr
noncomputable def c3078trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33efcc803ec0fb332ff370320cc8f32
noncomputable def c3078trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c3078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c3078trl c3078trr
noncomputable def c3078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3078tl c3078tr
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3078t⟩
theorem c3078tll_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tll.values = true := by
  decide +kernel
theorem c3078tlr_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tlr.values = true := by
  decide +kernel
theorem c3078tl_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3078tll c3078tlr (by decide +kernel) c3078tll_closed c3078tlr_closed
theorem c3078trl_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078trl.values = true := by
  decide +kernel
theorem c3078trr_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078trr.values = true := by
  decide +kernel
theorem c3078tr_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c3078trl c3078trr (by decide +kernel) c3078trl_closed c3078trr_closed
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3078tl c3078tr (by decide +kernel) c3078tl_closed c3078tr_closed
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 1141508477
noncomputable def c3079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3433cd003c403f130334300c0c3300cf0000c030f00f3c03ccc
noncomputable def c3079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcf30333c3ccfcf3300f80f3e300c8333203cc8cf3e
noncomputable def c3079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3079tl c3079tr
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3079t⟩
theorem c3079tl_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tl.values = true := by
  decide +kernel
theorem c3079tr_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tr.values = true := by
  decide +kernel
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3079tl c3079tr (by decide +kernel) c3079tl_closed c3079tr_closed
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 1151108477
noncomputable def c3080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8333200f3433cd03f3400f100fc430cc000c0300c0f330c0cd
noncomputable def c3080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc0cf30f3ccfcf3cc0cc30f3300f80f3e33cf8f0f3
noncomputable def c3080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c3080tl c3080tr
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3080t⟩
theorem c3080tl_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tl.values = true := by
  decide +kernel
theorem c3080tr_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tr.values = true := by
  decide +kernel
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c3080tl c3080tr (by decide +kernel) c3080tl_closed c3080tr_closed
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 3650316477
noncomputable def c3081tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f1cc030330c000c330300c033330c
noncomputable def c3081tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300fccc3c03330cccf3333303c8ccf203334cccd300cb3033
noncomputable def c3081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3081tl c3081tr
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3081t⟩
theorem c3081tl_closed : every (GhostNGram.checkLocal c3081M c3081S 2) c3081tl.values = true := by
  decide +kernel
theorem c3081tr_closed : every (GhostNGram.checkLocal c3081M c3081S 2) c3081tr.values = true := by
  decide +kernel
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 2) c3081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3081tl c3081tr (by decide +kernel) c3081tl_closed c3081tr_closed
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 4930316477
noncomputable def c3082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd0333400f1000c0300c0cc300cf1
noncomputable def c3082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f3333cc03c0333303c8ccf2cc0cc3333
noncomputable def c3082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3082tl c3082tr
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3082t⟩
theorem c3082tl_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082tl.values = true := by
  decide +kernel
theorem c3082tr_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082tr.values = true := by
  decide +kernel
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3082tl c3082tr (by decide +kernel) c3082tl_closed c3082tr_closed
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 8770316477
noncomputable def c3083tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c3c30c0cf03030cf0c000c00c303030c300c
noncomputable def c3083tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdf3c40cd03c70f133c70cd
noncomputable def c3083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c3083tll c3083tlr
noncomputable def c3083trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf3f230cc33303cb0f2c0c8332ccc83f2
noncomputable def c3083trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cf0ffc3cccf303c30ffccccf33fcf30f
noncomputable def c3083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3083trl c3083trr
noncomputable def c3083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3083tl c3083tr
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3083t⟩
theorem c3083tll_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tll.values = true := by
  decide +kernel
theorem c3083tlr_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tlr.values = true := by
  decide +kernel
theorem c3083tl_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c3083tll c3083tlr (by decide +kernel) c3083tll_closed c3083tlr_closed
theorem c3083trl_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083trl.values = true := by
  decide +kernel
theorem c3083trr_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083trr.values = true := by
  decide +kernel
theorem c3083tr_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3083trl c3083trr (by decide +kernel) c3083trl_closed c3083trr_closed
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3083tl c3083tr (by decide +kernel) c3083tl_closed c3083tr_closed
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 10050316477
noncomputable def c3084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc31f0c40313c33f0cc0c7f303033c3000c0c303cc3c0c
noncomputable def c3084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd0c3730d033700d3037cf1c3c4cf10037c0d
noncomputable def c3084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3084tll c3084tlr
noncomputable def c3084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333ccfc33c0ccc330ccf0f2cfcb0320f373cdccc8033
noncomputable def c3084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcc3cf0ffc3cc0ff03c00f33ccff3c03c30f
noncomputable def c3084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3084trl c3084trr
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3084t⟩
theorem c3084tll_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tll.values = true := by
  decide +kernel
theorem c3084tlr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tlr.values = true := by
  decide +kernel
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3084tll c3084tlr (by decide +kernel) c3084tll_closed c3084tlr_closed
theorem c3084trl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084trl.values = true := by
  decide +kernel
theorem c3084trr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084trr.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3084trl c3084trr (by decide +kernel) c3084trl_closed c3084trr_closed
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 12610316477
noncomputable def c3085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4f0c00c0c0cf033f0c
noncomputable def c3085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3c83cdc334ccdf3373cd
noncomputable def c3085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3085tll c3085tlr
noncomputable def c3085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33ccff3333cc333c0ccc33f0cf333
noncomputable def c3085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3c3ff0f333c30fc03cc0ff03f30f
noncomputable def c3085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3085trl c3085trr
noncomputable def c3085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3085tl c3085tr
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3085t⟩
theorem c3085tll_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tll.values = true := by
  decide +kernel
theorem c3085tlr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tlr.values = true := by
  decide +kernel
theorem c3085tl_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3085tll c3085tlr (by decide +kernel) c3085tll_closed c3085tlr_closed
theorem c3085trl_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085trl.values = true := by
  decide +kernel
theorem c3085trr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085trr.values = true := by
  decide +kernel
theorem c3085tr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3085trl c3085trr (by decide +kernel) c3085trl_closed c3085trr_closed
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3085tl c3085tr (by decide +kernel) c3085tl_closed c3085tr_closed
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 15170316477
noncomputable def c3086tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550009a1d00009a35c54000478d7150000000ca04b8bc6318f0c4f718c63c000035c92812e2e98c63c313d80098d02e2e04c63c0002d1aec2400000000600002800050c000bc6bb09313da6318f0
noncomputable def c3086tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c63c6e3017098f2f3c05c463cbcf2e2604d36dc00071ae483000a04d1aacb89c63cdb72a8e000120c05c268d9ba01711e366e8b89c631e6d017118c7974b898131e6d01540000e0800051ae483
noncomputable def c3086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24736112221) c3086tl c3086tr
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118f009a46314c6204c78d751ae8f1a9a340048000), (unpackWindows 5 3 5 0xb82e2602a80028000), c3086t⟩
theorem c3086tl_closed : every (GhostNGram.checkLocal c3086M c3086S 2) c3086tl.values = true := by
  decide +kernel
theorem c3086tr_closed : every (GhostNGram.checkLocal c3086M c3086S 2) c3086tr.values = true := by
  decide +kernel
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 2) c3086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24736112221) c3086tl c3086tr (by decide +kernel) c3086tl_closed c3086tr_closed
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 16450316477
noncomputable def c3087tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c730f1fcc30f031003c7f00c0cc30300c000c3f0303c030f30c
noncomputable def c3087tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccdf0334f0cdfc334fcf1ff3c43cf1fc3c40cf1cf3c4c0cd
noncomputable def c3087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c3087tll c3087tlr
noncomputable def c3087trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc0333f03c8ccf2f33c8c032f00c8fccd0f3373ccdff334c0f2
noncomputable def c3087trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccffc33f0ccff333fcc0fc033fcccccf333fccccc33f
noncomputable def c3087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c3087trl c3087trr
noncomputable def c3087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c3087tl c3087tr
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c3087t⟩
theorem c3087tll_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087tll.values = true := by
  decide +kernel
theorem c3087tlr_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087tlr.values = true := by
  decide +kernel
theorem c3087tl_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c3087tll c3087tlr (by decide +kernel) c3087tll_closed c3087tlr_closed
theorem c3087trl_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087trl.values = true := by
  decide +kernel
theorem c3087trr_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087trr.values = true := by
  decide +kernel
theorem c3087tr_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c3087trl c3087trr (by decide +kernel) c3087trl_closed c3087trr_closed
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c3087tl c3087tr (by decide +kernel) c3087tl_closed c3087tr_closed
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 17730316477
noncomputable def c3088tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f2fc0c8c0f2300c80ccd33334f0323c3340cf130334330c000c0300c003c7f0cd
noncomputable def c3088tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33f0ccff303ffc0ff333f0cccff03300ccffcf2333c8fcf2cc0cf3333
noncomputable def c3088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c3088tl c3088tr
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c3088t⟩
theorem c3088tl_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088tl.values = true := by
  decide +kernel
theorem c3088tr_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088tr.values = true := by
  decide +kernel
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c3088tl c3088tr (by decide +kernel) c3088tl_closed c3088tr_closed
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 19010316477
noncomputable def c3089tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf13c33f0c00c0c0cf0300f1
noncomputable def c3089tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2ff37032cccb3cd3337ccd0f34fcd
noncomputable def c3089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3089tll c3089tlr
noncomputable def c3089trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3ccccf3330cfc330ccff33
noncomputable def c3089trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3ff0fc33fccfff3f
noncomputable def c3089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3089trl c3089trr
noncomputable def c3089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3089tl c3089tr
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3089t⟩
theorem c3089tll_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tll.values = true := by
  decide +kernel
theorem c3089tlr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tlr.values = true := by
  decide +kernel
theorem c3089tl_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3089tll c3089tlr (by decide +kernel) c3089tll_closed c3089tlr_closed
theorem c3089trl_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089trl.values = true := by
  decide +kernel
theorem c3089trr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089trr.values = true := by
  decide +kernel
theorem c3089tr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3089trl c3089trr (by decide +kernel) c3089trl_closed c3089trr_closed
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3089tl c3089tr (by decide +kernel) c3089tl_closed c3089tr_closed
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 22850316477
noncomputable def c3090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c83cdcf34ccd03370cdf334cf103c70f13c300303033c0cfc33cf1
noncomputable def c3090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffff3f33ff33f30fc33f3cfccf33ccff330ccf0f2cfc8c33ccccff3
noncomputable def c3090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3090tl c3090tr
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3090t⟩
theorem c3090tl_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tl.values = true := by
  decide +kernel
theorem c3090tr_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tr.values = true := by
  decide +kernel
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3090tl c3090tr (by decide +kernel) c3090tl_closed c3090tr_closed
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 25410316477
noncomputable def c3091tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303330fc8cff2303c80fcd300c8ccf23033400f1033c4330c000c0300c0fc300ccd
noncomputable def c3091tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffccffccfffcf3ff30ff333fcc3ffcfcff303fcccfc33f30cccc0f330ffccc0ff
noncomputable def c3091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c3091tl c3091tr
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3091t⟩
theorem c3091tl_closed : every (GhostNGram.checkLocal c3091M c3091S 2) c3091tl.values = true := by
  decide +kernel
theorem c3091tr_closed : every (GhostNGram.checkLocal c3091M c3091S 2) c3091tr.values = true := by
  decide +kernel
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 2) c3091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c3091tl c3091tr (by decide +kernel) c3091tl_closed c3091tr_closed
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 1141548477
noncomputable def c3092tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c3092tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7fcc03c70f10f333ccc330cccf330fcc
noncomputable def c3092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3092tll c3092tlr
noncomputable def c3092trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff7032c3f43fd3fc7ff103f73fd
noncomputable def c3092trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c3092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3092trl c3092trr
noncomputable def c3092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3092tl c3092tr
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3092t⟩
theorem c3092tll_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tll.values = true := by
  decide +kernel
theorem c3092tlr_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tlr.values = true := by
  decide +kernel
theorem c3092tl_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3092tll c3092tlr (by decide +kernel) c3092tll_closed c3092tlr_closed
theorem c3092trl_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092trl.values = true := by
  decide +kernel
theorem c3092trr_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092trr.values = true := by
  decide +kernel
theorem c3092tr_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3092trl c3092trr (by decide +kernel) c3092trl_closed c3092trr_closed
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3092tl c3092tr (by decide +kernel) c3092tl_closed c3092tr_closed
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 1093572477
noncomputable def c3093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33000c3030ff000c03f0cfc3ff0
noncomputable def c3093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4fccf3303cccf33fcc
noncomputable def c3093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3093tll c3093tlr
noncomputable def c3093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd3fc7ff103f43fd
noncomputable def c3093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3cecf380cec0c800ec03b0ce
noncomputable def c3093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3093trl c3093trr
noncomputable def c3093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3093tl c3093tr
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3093t⟩
theorem c3093tll_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tll.values = true := by
  decide +kernel
theorem c3093tlr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tlr.values = true := by
  decide +kernel
theorem c3093tl_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3093tll c3093tlr (by decide +kernel) c3093tll_closed c3093tlr_closed
theorem c3093trl_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093trl.values = true := by
  decide +kernel
theorem c3093trr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093trr.values = true := by
  decide +kernel
theorem c3093tr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3093trl c3093trr (by decide +kernel) c3093trl_closed c3093trr_closed
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3093tl c3093tr (by decide +kernel) c3093tl_closed c3093tr_closed
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 1096772477
noncomputable def c3094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c3094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fccf3303cccf33fcc
noncomputable def c3094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3094tll c3094tlr
noncomputable def c3094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dcfc4ff1ffc40fd
noncomputable def c3094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3cecf380cefff7032c03b0ce
noncomputable def c3094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3094trl c3094trr
noncomputable def c3094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3094tl c3094tr
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3094t⟩
theorem c3094tll_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tll.values = true := by
  decide +kernel
theorem c3094tlr_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tlr.values = true := by
  decide +kernel
theorem c3094tl_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3094tll c3094tlr (by decide +kernel) c3094tll_closed c3094tlr_closed
theorem c3094trl_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094trl.values = true := by
  decide +kernel
theorem c3094trr_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094trr.values = true := by
  decide +kernel
theorem c3094tr_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3094trl c3094trr (by decide +kernel) c3094trl_closed c3094trr_closed
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3094tl c3094tr (by decide +kernel) c3094tl_closed c3094tr_closed
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 1099972477
noncomputable def c3095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc7fcccf30fcc03c7ccc3030ccc3fc00300fc33f0ffc03cc
noncomputable def c3095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3cecf380ce003b00ec3380323ff7ffd0ff7ff103f70fdcff7032
noncomputable def c3095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3095tl c3095tr
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3095t⟩
theorem c3095tl_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tl.values = true := by
  decide +kernel
theorem c3095tr_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tr.values = true := by
  decide +kernel
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3095tl c3095tr (by decide +kernel) c3095tl_closed c3095tr_closed
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 1109572477
noncomputable def c3096tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4300c0cf303fcc00fc033f0000c033300fcc00ff0
noncomputable def c3096tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303333338c3ce33f38c032303f40cfd03ff4c0ce
noncomputable def c3096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3096tl c3096tr
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3096t⟩
theorem c3096tl_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tl.values = true := by
  decide +kernel
theorem c3096tr_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tr.values = true := by
  decide +kernel
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3096tl c3096tr (by decide +kernel) c3096tl_closed c3096tr_closed
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 1112772477
noncomputable def c3097tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c3097tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4331ccc4f31ff30c310f333cc3f33c31
noncomputable def c3097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3097tll c3097tlr
noncomputable def c3097trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd3fc7ff1c3c43f1cfc40fd
noncomputable def c3097trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00e3ff7ffdc0c80ce
noncomputable def c3097tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3097trl c3097trr
noncomputable def c3097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3097tl c3097tr
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3097t⟩
theorem c3097tll_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tll.values = true := by
  decide +kernel
theorem c3097tlr_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tlr.values = true := by
  decide +kernel
theorem c3097tl_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3097tll c3097tlr (by decide +kernel) c3097tll_closed c3097tlr_closed
theorem c3097trl_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097trl.values = true := by
  decide +kernel
theorem c3097trr_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097trr.values = true := by
  decide +kernel
theorem c3097tr_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3097trl c3097trr (by decide +kernel) c3097trl_closed c3097trr_closed
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3097tl c3097tr (by decide +kernel) c3097tl_closed c3097tr_closed
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 1115972477
noncomputable def c3098tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f30cccf3303cc3fc3ff000c03f0cfc0c0c
noncomputable def c3098tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c3098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3098tll c3098tlr
noncomputable def c3098trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c0c8c32cff4ffdfff7c32
noncomputable def c3098trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3cf38c33033b0ce0f3bc33
noncomputable def c3098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c3098trl c3098trr
noncomputable def c3098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3098tl c3098tr
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3098t⟩
theorem c3098tll_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tll.values = true := by
  decide +kernel
theorem c3098tlr_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tlr.values = true := by
  decide +kernel
theorem c3098tl_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3098tll c3098tlr (by decide +kernel) c3098tll_closed c3098tlr_closed
theorem c3098trl_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098trl.values = true := by
  decide +kernel
theorem c3098trr_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098trr.values = true := by
  decide +kernel
theorem c3098tr_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c3098trl c3098trr (by decide +kernel) c3098trl_closed c3098trr_closed
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3098tl c3098tr (by decide +kernel) c3098tl_closed c3098tr_closed
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 1119172477
noncomputable def c3099tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f43fcc003c40ff103fc0300c000c003f00cfc033cc
noncomputable def c3099tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3333f3b30330ccccccce03ff4c03230338c3ce
noncomputable def c3099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c3099tl c3099tr
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3099t⟩
theorem c3099tl_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tl.values = true := by
  decide +kernel
theorem c3099tr_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tr.values = true := by
  decide +kernel
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c3099tl c3099tr (by decide +kernel) c3099tl_closed c3099tr_closed
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 1125572477
noncomputable def c3100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc0f333ccff30cccffc0c0ccfc003030c03f03fc3ccc
noncomputable def c3100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb032c0fb0fe3ff43fdcff40fd3fc7ff1c3f7ffd
noncomputable def c3100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3100tl c3100tr
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3100t⟩
theorem c3100tl_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tl.values = true := by
  decide +kernel
theorem c3100tr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tr.values = true := by
  decide +kernel
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3100tl c3100tr (by decide +kernel) c3100tl_closed c3100tr_closed
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 1128772477
noncomputable def c3101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ccffc0c0c03333f000c3c300fc0ff0
noncomputable def c3101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f1c3c4fccf3303cccf33fcc
noncomputable def c3101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3101tll c3101tlr
noncomputable def c3101trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fd3fc7ff130f70fd
noncomputable def c3101trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3f83fecffb03efff703200f80fe
noncomputable def c3101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3101trl c3101trr
noncomputable def c3101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3101tl c3101tr
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3101t⟩
theorem c3101tll_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tll.values = true := by
  decide +kernel
theorem c3101tlr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tlr.values = true := by
  decide +kernel
theorem c3101tl_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3101tll c3101tlr (by decide +kernel) c3101tll_closed c3101tlr_closed
theorem c3101trl_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101trl.values = true := by
  decide +kernel
theorem c3101trr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101trr.values = true := by
  decide +kernel
theorem c3101tr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3101trl c3101trr (by decide +kernel) c3101trl_closed c3101trr_closed
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3101tl c3101tr (by decide +kernel) c3101tl_closed c3101tr_closed
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 1131972477
noncomputable def c3102tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30cccf3303cc3fc3ff000c03f0cfc0c0c
noncomputable def c3102tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ff103f70fd0fc73f1ff300f1c3c4ff1
noncomputable def c3102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3102tll c3102tlr
noncomputable def c3102trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc32c0f8c3efff70320ff73fd3ff4c32
noncomputable def c3102trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333ffbffe30cc3fec3f8cfef3fb3fe
noncomputable def c3102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3102trl c3102trr
noncomputable def c3102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3102tl c3102tr
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3102t⟩
theorem c3102tll_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tll.values = true := by
  decide +kernel
theorem c3102tlr_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tlr.values = true := by
  decide +kernel
theorem c3102tl_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3102tll c3102tlr (by decide +kernel) c3102tll_closed c3102tlr_closed
theorem c3102trl_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102trl.values = true := by
  decide +kernel
theorem c3102trr_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102trr.values = true := by
  decide +kernel
theorem c3102tr_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3102trl c3102trr (by decide +kernel) c3102trl_closed c3102trr_closed
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3102tl c3102tr (by decide +kernel) c3102tl_closed c3102tr_closed
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 1141572477
noncomputable def c3103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7fcc03c73ccf3303cc3f30c0c3fc3ff00fc003033c3cf0cfc0ccc
noncomputable def c3103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3fecff80fec0cb03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c3103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3103tl c3103tr
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3103t⟩
theorem c3103tl_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tl.values = true := by
  decide +kernel
theorem c3103tr_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tr.values = true := by
  decide +kernel
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3103tl c3103tr (by decide +kernel) c3103tl_closed c3103tr_closed
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 1144772477
noncomputable def c3104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0cf030ff000c03f0cfc3ff0
noncomputable def c3104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c3104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3104tll c3104tlr
noncomputable def c3104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3fecff80fec0cb03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c3104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3104tl c3104tr
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3104t⟩
theorem c3104tll_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tll.values = true := by
  decide +kernel
theorem c3104tlr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tlr.values = true := by
  decide +kernel
theorem c3104tl_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3104tll c3104tlr (by decide +kernel) c3104tll_closed c3104tlr_closed
theorem c3104tr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tr.values = true := by
  decide +kernel
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3104tl c3104tr (by decide +kernel) c3104tl_closed c3104tr_closed
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 1151172477
noncomputable def c3105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030cccf330ff000c03f0cfc3ff0
noncomputable def c3105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f13f33fcc03c43f1
noncomputable def c3105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c3105tll c3105tlr
noncomputable def c3105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0cb03e03f8ffdc3f43fdcff7ffd
noncomputable def c3105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf3cff8c3333cc3f3
noncomputable def c3105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3105trl c3105trr
noncomputable def c3105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3105tl c3105tr
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3105t⟩
theorem c3105tll_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tll.values = true := by
  decide +kernel
theorem c3105tlr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tlr.values = true := by
  decide +kernel
theorem c3105tl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c3105tll c3105tlr (by decide +kernel) c3105tll_closed c3105tlr_closed
theorem c3105trl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105trl.values = true := by
  decide +kernel
theorem c3105trr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105trr.values = true := by
  decide +kernel
theorem c3105tr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3105trl c3105trr (by decide +kernel) c3105trl_closed c3105trr_closed
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3105tl c3105tr (by decide +kernel) c3105tl_closed c3105tr_closed
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 1093580477
noncomputable def c3106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c0cb00e03f4ff1ffc70fd0fc40f1c3c4ccc00c0c0cf3333f1
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3106t⟩
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  decide +kernel
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 1096780477
noncomputable def c3107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c3107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf032c0380fdcfc4ff1ffc70fd
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3107t⟩
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tl.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tr.values = true := by
  decide +kernel
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 1099980477
noncomputable def c3108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf032c03b0fdffc40fd00cb3f1c3c43f1f3300303030ccc03c4ff1
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3108t⟩
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108t.values = true := by
  decide +kernel
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 1103180477
noncomputable def c3109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf00e00cf0fdffc40fdc0cb3f1c3c43f1f3300303030ccc03c4ff1
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3109t⟩
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  decide +kernel
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 1109580477
noncomputable def c3110tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc3c330f3300c0303c0c0f0c0fc30000c030303c0c03330
noncomputable def c3110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd0c3f40ff10ffc400fd003c403f13f33033cc3cf3033f1
noncomputable def c3110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c3110tll c3110tlr
noncomputable def c3110trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0ef3038c3323003bc00e30ff4c032333f43cfd00ff4cc32
noncomputable def c3110trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cf3c33ccccf30f33333bcccef0c38c0cef033b3033
noncomputable def c3110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c3110trl c3110trr
noncomputable def c3110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c3110tl c3110tr
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c3110t⟩
theorem c3110tll_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tll.values = true := by
  decide +kernel
theorem c3110tlr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tlr.values = true := by
  decide +kernel
theorem c3110tl_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c3110tll c3110tlr (by decide +kernel) c3110tll_closed c3110tlr_closed
theorem c3110trl_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110trl.values = true := by
  decide +kernel
theorem c3110trr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110trr.values = true := by
  decide +kernel
theorem c3110tr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c3110trl c3110trr (by decide +kernel) c3110trl_closed c3110trr_closed
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c3110tl c3110tr (by decide +kernel) c3110tl_closed c3110tr_closed
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 1112780477
noncomputable def c3111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4f3130c7c31fcc4fcc3333cccffc0030f0c3cf03033fcc
noncomputable def c3111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c33b3cec0c8ffdfff700e0ff4cfdf3f40fd3fc7ff1c3f73fd
noncomputable def c3111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3111tl c3111tr
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3111t⟩
theorem c3111tl_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tl.values = true := by
  decide +kernel
theorem c3111tr_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tr.values = true := by
  decide +kernel
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3111tl c3111tr (by decide +kernel) c3111tl_closed c3111tr_closed
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 1115980477
noncomputable def c3112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70fd33f7ff1cfc4ff103f70f1ff300f1f3300303030ccc3f303f1
noncomputable def c3112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f0cfcf3cf3b00ec338c333cc8c32f0cbffdcff4ffdc0cbf32
noncomputable def c3112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3112tl c3112tr
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3112t⟩
theorem c3112tl_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tl.values = true := by
  decide +kernel
theorem c3112tr_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tr.values = true := by
  decide +kernel
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3112tl c3112tr (by decide +kernel) c3112tl_closed c3112tr_closed
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 1119180477
noncomputable def c3113tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100fc4fccc0cf30f3cc0c330f0cc000c0300c0f0303ccc
noncomputable def c3113tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd300c8ccfd0f3f403fd303f430fd03fc43ff1003f40cfd
noncomputable def c3113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3113tll c3113tlr
noncomputable def c3113trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccef333bc30e3033bc0ce3303bcc0e30cc8c00ef0038c30e
noncomputable def c3113trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cf33333cccf30f3cf0ccfc33cc0ccf0330f0cc3333
noncomputable def c3113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c3113trl c3113trr
noncomputable def c3113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c3113tl c3113tr
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c3113t⟩
theorem c3113tll_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113tll.values = true := by
  decide +kernel
theorem c3113tlr_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113tlr.values = true := by
  decide +kernel
theorem c3113tl_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3113tll c3113tlr (by decide +kernel) c3113tll_closed c3113tlr_closed
theorem c3113trl_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113trl.values = true := by
  decide +kernel
theorem c3113trr_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113trr.values = true := by
  decide +kernel
theorem c3113tr_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c3113trl c3113trr (by decide +kernel) c3113trl_closed c3113trr_closed
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c3113tl c3113tr (by decide +kernel) c3113tl_closed c3113tr_closed
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 1125580477
noncomputable def c3114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf032c0f80fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3114t⟩
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  decide +kernel
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 1128780477
noncomputable def c3115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303330c31
noncomputable def c3115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff4cfd03f70fdf3f4ffd
noncomputable def c3115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3115tl c3115tr
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3115t⟩
theorem c3115tl_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tl.values = true := by
  decide +kernel
theorem c3115tr_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tr.values = true := by
  decide +kernel
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3115tl c3115tr (by decide +kernel) c3115tl_closed c3115tr_closed
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 1131980477
noncomputable def c3116tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc00c0c0c3330fcc
noncomputable def c3116tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdcfc4ff1ffc70fd
noncomputable def c3116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3116tll c3116tlr
noncomputable def c3116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfffe30cf3fe33fbcfe3ffbc3ec0f8c3e30c8ffdfff7032f0cb0fe
noncomputable def c3116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3116tl c3116tr
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3116t⟩
theorem c3116tll_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tll.values = true := by
  decide +kernel
theorem c3116tlr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tlr.values = true := by
  decide +kernel
theorem c3116tl_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3116tll c3116tlr (by decide +kernel) c3116tll_closed c3116tlr_closed
theorem c3116tr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tr.values = true := by
  decide +kernel
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3116tl c3116tr (by decide +kernel) c3116tl_closed c3116tr_closed
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 1135180477
noncomputable def c3117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c0cb03e03f4ff1ffc70fd0fc40f1c3c4ccc00c0c0cf3333f1
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3117t⟩
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  decide +kernel
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 1141580477
noncomputable def c3118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc7fccf330fcc03c7ff03033cf000c0cf03fc0ccc
noncomputable def c3118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff40fd3fc7ff1c3f4ffd
noncomputable def c3118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3118tl c3118tr
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3118t⟩
theorem c3118tl_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tl.values = true := by
  decide +kernel
theorem c3118tr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tr.values = true := by
  decide +kernel
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3118tl c3118tr (by decide +kernel) c3118tl_closed c3118tr_closed
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 1144780477
noncomputable def c3119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4ccc00c0c0cf033ccc
noncomputable def c3119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf032c0f80fdcfc4ff1ffc70fd
noncomputable def c3119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3119tl c3119tr
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3119t⟩
theorem c3119tl_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tl.values = true := by
  decide +kernel
theorem c3119tr_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tr.values = true := by
  decide +kernel
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3119tl c3119tr (by decide +kernel) c3119tl_closed c3119tr_closed
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 1151180477
noncomputable def c3120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff103f73f1c3c43f13fc4fccff30ccc00c0c0cf3300f1
noncomputable def c3120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3cff8c33f3cf032c0f8ffd0ff73fdfff70fe
noncomputable def c3120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3120tl c3120tr
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3120t⟩
theorem c3120tl_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tl.values = true := by
  decide +kernel
theorem c3120tr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tr.values = true := by
  decide +kernel
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3120tl c3120tr (by decide +kernel) c3120tl_closed c3120tr_closed
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 2370388477
noncomputable def c3121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cff20fcb3f2ffc803203f70fd03c4030c030c0cc3c7032
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3121t⟩
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  decide +kernel
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 3650388477
noncomputable def c3122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb03d03f70fdc0c40f100c0c3030330f1
noncomputable def c3122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc0f333cff2f3c83f2cfcbff2
noncomputable def c3122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3122tl c3122tr
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3122t⟩
theorem c3122tl_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tl.values = true := by
  decide +kernel
theorem c3122tr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tr.values = true := by
  decide +kernel
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3122tl c3122tr (by decide +kernel) c3122tl_closed c3122tr_closed
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 6210388477
noncomputable def c3123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c0333fcbff230cc3f2c3f7032c3c403030300f103f73f2
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3123t⟩
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  decide +kernel
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 8770388477
noncomputable def c3124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4f0c03c70f1303030c00c000cc03330c
noncomputable def c3124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf0fcb3f2c0c80f2c3c8ff2
noncomputable def c3124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3124tl c3124tr
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3124t⟩
theorem c3124tl_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tl.values = true := by
  decide +kernel
theorem c3124tr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tr.values = true := by
  decide +kernel
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3124tl c3124tr (by decide +kernel) c3124tl_closed c3124tr_closed
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 12610388477
noncomputable def c3125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cfc83ff230cc8c032330c8cf3230ff4c0fd333f43c0c000c0300c003c4cffd
noncomputable def c3125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c330f0fc3cfccfcffcf3cf3ccfcf3f33cf0cf3333cc3cc0c0f
noncomputable def c3125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c3125tl c3125tr
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3125t⟩
theorem c3125tl_closed : every (GhostNGram.checkLocal c3125M c3125S 2) c3125tl.values = true := by
  decide +kernel
theorem c3125tr_closed : every (GhostNGram.checkLocal c3125M c3125S 2) c3125tr.values = true := by
  decide +kernel
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 2) c3125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c3125tl c3125tr (by decide +kernel) c3125tl_closed c3125tr_closed
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 15170388477
noncomputable def c3126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff3fc83f2cfcbff2c3f70f103f7c0c00c0c0c03c7032
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3126t⟩
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126t.values = true := by
  decide +kernel
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 1093596477
noncomputable def c3127tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540026676d0b000999d0000d7a4a06b6a8133b340000000ca04000266d7952daa04cecd0002cdafb242da004cecd21680000b2400000000600002800050cada00002c9216a8133b34
noncomputable def c3127tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85a004cdb6eb6801336db000a04cdaae1638000483000136bd20cb6801336dbb56c002613805b266d83eb42c00261380550000382b42c99b6b06d5b266dac1b42c0000e08aa38000483
noncomputable def c3127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24467921601) c3127tl c3127tr
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1339b5e99b40048000), (unpackWindows 12 3 5 0xb56d685805b56d585aa5b56b6842d02da002a80028000), c3127t⟩
theorem c3127tl_closed : every (GhostNGram.checkLocal c3127M c3127S 2) c3127tl.values = true := by
  decide +kernel
theorem c3127tr_closed : every (GhostNGram.checkLocal c3127M c3127S 2) c3127tr.values = true := by
  decide +kernel
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 2) c3127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24467921601) c3127tl c3127tr (by decide +kernel) c3127tl_closed c3127tr_closed
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 1096796477
noncomputable def c3128tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef7801fe6c015e9cff9b1ef78135e6c7bde01cf9b0af78135e6c2bde007f9b0af7800de6c7bde00379b0002800050c000000006039628000180000b98cf890af78073e6c
noncomputable def c3128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef781bb7f1015e39edfc405781bb7f12f2c04e7f15fcb0009ae52bde06edfc4000273199501540027275fcb000068d0000000ca0400046692817f2c000e655fcb0000fa5
noncomputable def c3128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2184796177025) c3128tll c3128tlr
noncomputable def c3128trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5e2731b4e7bf80026d59efe0000b36000b9fedfc405500003827bf8000ed3805783fb7f12bde0fedfc4af7a6bb7f17bde39edfc4057a6bb7f17bde9aedfc5ef783fb7f1
noncomputable def c3128trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1efe001fddb01789cff76defe0135ddb7bf801cf76cafe0135ddb2bf8007f76cafe000dddb7bf8003776c00066334832bf804e6df8aa38000483000a04e62acafe0073ddb
noncomputable def c3128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2129766910846) c3128trl c3128trr
noncomputable def c3128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753647728625) c3128tl c3128tr
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x9cfc00f8139026b98cc039a731001a00240018000), (unpackWindows 10 3 5 0x1efe15fc0178fe59ef795ef015e02a80028000), c3128t⟩
theorem c3128tll_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128tll.values = true := by
  decide +kernel
theorem c3128tlr_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128tlr.values = true := by
  decide +kernel
theorem c3128tl_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2184796177025) c3128tll c3128tlr (by decide +kernel) c3128tll_closed c3128tlr_closed
theorem c3128trl_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128trl.values = true := by
  decide +kernel
theorem c3128trr_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128trr.values = true := by
  decide +kernel
theorem c3128tr_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2129766910846) c3128trl c3128trr (by decide +kernel) c3128trl_closed c3128trr_closed
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753647728625) c3128tl c3128tr (by decide +kernel) c3128tl_closed c3128tr_closed
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 1099996477
noncomputable def c3129tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd7a4a061aa8133c5c0000000ca04b8a8133c5c00000000600002800050c000b36bf092b8a8133c5c
noncomputable def c3129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd43499deb0755c2677ac1c43499deb0405c2677ac10154002667710d000999dd434002667715c2677ac1
noncomputable def c3129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40294293) c3129tll c3129tlr
noncomputable def c3129tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x86a004cefacb880133bebae2004cefac0004daf4832a8e000120e1a38000483000a04cdaaf55c000984e017099b60fb15c000984e86a0000349b10d0000382d4340000e0ab880000d262e2004cf4db10d000984e
noncomputable def c3129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c3129tl c3129tr
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1339b5e99b40048000), (unpackWindows 14 3 5 0x350d621ad5718ae005c4355ae2a5c561a857102e2002a80028000), c3129t⟩
theorem c3129tll_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129tll.values = true := by
  decide +kernel
theorem c3129tlr_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129tlr.values = true := by
  decide +kernel
theorem c3129tl_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40294293) c3129tll c3129tlr (by decide +kernel) c3129tll_closed c3129tlr_closed
theorem c3129tr_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129tr.values = true := by
  decide +kernel
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c3129tl c3129tr (by decide +kernel) c3129tl_closed c3129tr_closed
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 1109596477
noncomputable def c3130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f400f103fc4c0fd0c03033cc000c033300fcc03fcc
noncomputable def c3130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3cc0cc03f30cfccc3ce300c8c0ce33338cfce
noncomputable def c3130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3130tl c3130tr
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3130t⟩
theorem c3130tl_closed : every (GhostNGram.checkLocal c3130M c3130S 2) c3130tl.values = true := by
  decide +kernel
theorem c3130tr_closed : every (GhostNGram.checkLocal c3130M c3130S 2) c3130tr.values = true := by
  decide +kernel
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 2) c3130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3130tl c3130tr (by decide +kernel) c3130tl_closed c3130tr_closed
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 1119196477
noncomputable def c3131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c0fd033f40ffd0ff3000f1000c0300c0cf300ff1
noncomputable def c3131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30fccc03f30cfcf303333338c3ce33f383333
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3131t⟩
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131tl.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131tr.values = true := by
  decide +kernel
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 1125596477
noncomputable def c3132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd0ff333fcc003c730cc0cf30300c000c33030cc03333cc
noncomputable def c3132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30cfcf33f303fccc3fe33ff8c03e33ff4c032303fb3033
noncomputable def c3132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3132tl c3132tr
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3132t⟩
theorem c3132tl_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tl.values = true := by
  decide +kernel
theorem c3132tr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tr.values = true := by
  decide +kernel
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3132tl c3132tr (by decide +kernel) c3132tl_closed c3132tr_closed
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 1141596477
noncomputable def c3133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc43fcc003c4300c000c033f00ffc033cc
noncomputable def c3133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf30330cfccc3fe03ff4c032303f8cffe
noncomputable def c3133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c3133tl c3133tr
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3133t⟩
theorem c3133tl_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tl.values = true := by
  decide +kernel
theorem c3133tr_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tr.values = true := by
  decide +kernel
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c3133tl c3133tr (by decide +kernel) c3133tl_closed c3133tr_closed
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 1151196477
noncomputable def c3134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcccffe303f8c3fecc0cc0ffd03fc4c0fd0ff3000300c03033cc003c4c032
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3134t⟩
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 2) c3134t.values = true := by
  decide +kernel
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 1160692477
noncomputable def c3135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce30cf032f3c400d03380f1c3c4c0c00c3030f030cf1
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3135t⟩
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135t.values = true := by
  decide +kernel
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 1160772477
noncomputable def c3136tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c3136tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fccf3303cccf33fcc
noncomputable def c3136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3136tll c3136tlr
noncomputable def c3136trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dcfc4ff1ffc40fd
noncomputable def c3136trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3cecf380cefff7032c03b0ce
noncomputable def c3136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3136trl c3136trr
noncomputable def c3136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3136tl c3136tr
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3136t⟩
theorem c3136tll_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tll.values = true := by
  decide +kernel
theorem c3136tlr_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tlr.values = true := by
  decide +kernel
theorem c3136tl_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3136tll c3136tlr (by decide +kernel) c3136tll_closed c3136tlr_closed
theorem c3136trl_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136trl.values = true := by
  decide +kernel
theorem c3136trr_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136trr.values = true := by
  decide +kernel
theorem c3136tr_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3136trl c3136trr (by decide +kernel) c3136trl_closed c3136trr_closed
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3136tl c3136tr (by decide +kernel) c3136tl_closed c3136tr_closed
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 8847044477
noncomputable def c3137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33003c0cef3c7032c3380f1c3c4c0c00c3030f030cf1
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3137t⟩
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  decide +kernel
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 21647044477
noncomputable def c3138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1f3300f1c3c40ccc3330f000c00f03030ccc
noncomputable def c3138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3fc33803330cc00ec0380f2ffc7032c3c80ce
noncomputable def c3138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3138tl c3138tr
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3138t⟩
theorem c3138tl_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tl.values = true := by
  decide +kernel
theorem c3138tr_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tr.values = true := by
  decide +kernel
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3138tl c3138tr (by decide +kernel) c3138tl_closed c3138tr_closed
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 1173460477
noncomputable def c3139t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303303334c0323033800f1000c033300c030030d
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c3139t⟩
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139t.values = true := by
  decide +kernel
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 1173468477
noncomputable def c3140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3200c38cc3203334c03230cc8300c0f0303330000c00c300fcc000f1
noncomputable def c3140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfcf3ff3cfccf30f3cf3cf3033cf0ccc3ce30338ccce33f3b3333
noncomputable def c3140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c3140tl c3140tr
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3140t⟩
theorem c3140tl_closed : every (GhostNGram.checkLocal c3140M c3140S 2) c3140tl.values = true := by
  decide +kernel
theorem c3140tr_closed : every (GhostNGram.checkLocal c3140M c3140S 2) c3140tr.values = true := by
  decide +kernel
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 2) c3140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c3140tl c3140tr (by decide +kernel) c3140tl_closed c3140tr_closed
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 1173500477
noncomputable def c3141t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0ccc0323033803cd003c40ccd03f3403310ffc0300c0f3c000300ccc030f00cfc00f31
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c3141t⟩
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141t.values = true := by
  decide +kernel
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 1173540477
noncomputable def c3142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400f13c3c7f0f1fccc0300c000c033303ccc3f00c
noncomputable def c3142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cfc0323033bc0ce3f3f7fcfdfccf40cfd0f3f4c032
noncomputable def c3142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c3142tl c3142tr
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c3142t⟩
theorem c3142tl_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142tl.values = true := by
  decide +kernel
theorem c3142tr_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142tr.values = true := by
  decide +kernel
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c3142tl c3142tr (by decide +kernel) c3142tl_closed c3142tr_closed
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 1173572477
noncomputable def c3143t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3333b3033033f4c0323033833cc003c403f0000c033300c0300ff1
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c3143t⟩
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 2) c3143t.values = true := by
  decide +kernel
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 1173580477
noncomputable def c3144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc8c032330c800fd003c403f1033f430cc0c0303c0c0ccc000300c0c03c300fcc03ccc
noncomputable def c3144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffcf3cf3ccfcf3f33cf0cf3333cc3cccfce33338c3ce33c38c00e33038c30e3033b3033
noncomputable def c3144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c3144tl c3144tr
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3144t⟩
theorem c3144tl_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144tl.values = true := by
  decide +kernel
theorem c3144tr_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144tr.values = true := by
  decide +kernel
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c3144tl c3144tr (by decide +kernel) c3144tl_closed c3144tr_closed
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 1176652477
noncomputable def c3145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc7031c3300310cc400c3030cf000c0c30f3c00cc
noncomputable def c3145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc338c33c0c800e033b3cd3f370cdc3c40cd0f34032
noncomputable def c3145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3145tl c3145tr
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3145t⟩
theorem c3145tl_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145tl.values = true := by
  decide +kernel
theorem c3145tr_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145tr.values = true := by
  decide +kernel
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3145tl c3145tr (by decide +kernel) c3145tl_closed c3145tr_closed
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 1176660477
noncomputable def c3146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4331ccc4f31f3c0c0c00c0c3033c0031
noncomputable def c3146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf032033b0ce0f373cd00340cdc334fcd
noncomputable def c3146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3146tl c3146tr
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3146t⟩
theorem c3146tl_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tl.values = true := by
  decide +kernel
theorem c3146tr_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tr.values = true := by
  decide +kernel
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3146tl c3146tr (by decide +kernel) c3146tl_closed c3146tr_closed
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 1176668477
noncomputable def c3147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0cec338fcd0f373cdc0c80f1ccc4f31303003033c3cf00cc70f1
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3147t⟩
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  decide +kernel
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 1176732477
noncomputable def c3148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc7c31f330c310cc4c0cf030cf000c3c30f3c0ccc
noncomputable def c3148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce30cf00efff703203383fdcff4cfd03c70f1f3f4ffd
noncomputable def c3148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c3148tl c3148tr
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3148t⟩
theorem c3148tl_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tl.values = true := by
  decide +kernel
theorem c3148tr_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tr.values = true := by
  decide +kernel
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c3148tl c3148tr (by decide +kernel) c3148tl_closed c3148tr_closed
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 1176740477
noncomputable def c3149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31f3c0c0c00c3c3033c3c31
noncomputable def c3149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce30cfffdc0c80ce0ff73fdf0f4cfdf3f4ffd
noncomputable def c3149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3149tl c3149tr
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3149t⟩
theorem c3149tl_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149tl.values = true := by
  decide +kernel
theorem c3149tr_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149tr.values = true := by
  decide +kernel
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3149tl c3149tr (by decide +kernel) c3149tl_closed c3149tr_closed
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 1176772477
noncomputable def c3150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c3150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f0c4331ccc7fcc0f333cc3f30c31
noncomputable def c3150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3150tll c3150tlr
noncomputable def c3150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdffc4cfdf3f73f103c70f10fc4ff1
noncomputable def c3150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00e3ff7ffdc0c80ce
noncomputable def c3150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3150trl c3150trr
noncomputable def c3150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c3150tl c3150tr
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3150t⟩
theorem c3150tll_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tll.values = true := by
  decide +kernel
theorem c3150tlr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tlr.values = true := by
  decide +kernel
theorem c3150tl_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3150tll c3150tlr (by decide +kernel) c3150tll_closed c3150tlr_closed
theorem c3150trl_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150trl.values = true := by
  decide +kernel
theorem c3150trr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150trr.values = true := by
  decide +kernel
theorem c3150tr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3150trl c3150trr (by decide +kernel) c3150trl_closed c3150trr_closed
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c3150tl c3150tr (by decide +kernel) c3150tl_closed c3150tr_closed
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 1176780477
noncomputable def c3151tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333ff03033cf000c3c3033c0ff0
noncomputable def c3151tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc7c313f33fcc30c4331
noncomputable def c3151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3151tll c3151tlr
noncomputable def c3151trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f4ff1c3c43f1cfc7ff1
noncomputable def c3151trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0cecf3b00e3ff7ffdc0c80ce
noncomputable def c3151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3151trl c3151trr
noncomputable def c3151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3151tl c3151tr
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3151t⟩
theorem c3151tll_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tll.values = true := by
  decide +kernel
theorem c3151tlr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tlr.values = true := by
  decide +kernel
theorem c3151tl_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3151tll c3151tlr (by decide +kernel) c3151tll_closed c3151tlr_closed
theorem c3151trl_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151trl.values = true := by
  decide +kernel
theorem c3151trr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151trr.values = true := by
  decide +kernel
theorem c3151tr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3151trl c3151trr (by decide +kernel) c3151trl_closed c3151trr_closed
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3151tl c3151tr (by decide +kernel) c3151tl_closed c3151tr_closed
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 8863044477
noncomputable def c3152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c730c3c30c0c00c000cc03030c
noncomputable def c3152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f233cb33200cb0320cc80f2
noncomputable def c3152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3152tll c3152tlr
noncomputable def c3152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3ff0f333fc0f3fccc0f3c3cf330ccf333cf380cec3383ce30cccf3
noncomputable def c3152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3152tl c3152tr
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c3152t⟩
theorem c3152tll_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tll.values = true := by
  decide +kernel
theorem c3152tlr_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tlr.values = true := by
  decide +kernel
theorem c3152tl_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3152tll c3152tlr (by decide +kernel) c3152tll_closed c3152tlr_closed
theorem c3152tr_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tr.values = true := by
  decide +kernel
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3152tl c3152tr (by decide +kernel) c3152tl_closed c3152tr_closed
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 21663044477
noncomputable def c3153tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133303cccf300cc00c0c0c3c330cc
noncomputable def c3153tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ecfc800ec03b0f2c0cb33203c8cf2
noncomputable def c3153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3153tll c3153tlr
noncomputable def c3153trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333c0ccc330ccf3ce033b0ce0f38033
noncomputable def c3153trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffff3f33ffc3f33ccff330fcf3f
noncomputable def c3153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3153trl c3153trr
noncomputable def c3153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c3153tl c3153tr
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c3153t⟩
theorem c3153tll_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tll.values = true := by
  decide +kernel
theorem c3153tlr_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tlr.values = true := by
  decide +kernel
theorem c3153tl_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3153tll c3153tlr (by decide +kernel) c3153tll_closed c3153tlr_closed
theorem c3153trl_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153trl.values = true := by
  decide +kernel
theorem c3153trr_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153trr.values = true := by
  decide +kernel
theorem c3153tr_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3153trl c3153trr (by decide +kernel) c3153trl_closed c3153trr_closed
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c3153tl c3153tr (by decide +kernel) c3153tl_closed c3153tr_closed
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 1192708477
noncomputable def c3154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d33370f133c7cf1f030c3100c3c3030300f1
noncomputable def c3154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cff3e03fb0fe0cfb33ec0c803ec0f8f3e
noncomputable def c3154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3154tl c3154tr
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3154t⟩
theorem c3154tl_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154tl.values = true := by
  decide +kernel
theorem c3154tr_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154tr.values = true := by
  decide +kernel
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3154tl c3154tr (by decide +kernel) c3154tl_closed c3154tr_closed
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 1192772477
noncomputable def c3155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c43cccf300cc00c3c3030330cc
noncomputable def c3155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb032c3c4c3d33f403e
noncomputable def c3155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3155tl c3155tr
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3155t⟩
theorem c3155tl_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tl.values = true := by
  decide +kernel
theorem c3155tr_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tr.values = true := by
  decide +kernel
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3155tl c3155tr (by decide +kernel) c3155tl_closed c3155tr_closed
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 1192780477
noncomputable def c3156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303330c31
noncomputable def c3156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c3303fb032c0fb0fe3ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c3156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3156tl c3156tr
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3156t⟩
theorem c3156tl_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156tl.values = true := by
  decide +kernel
theorem c3156tr_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156tr.values = true := by
  decide +kernel
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3156tl c3156tr (by decide +kernel) c3156tl_closed c3156tr_closed
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3157M : Machine 4 := unpackMachine4 1205452477
noncomputable def c3157tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c3157tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff333cc3f33ccc03330cc33303cc
noncomputable def c3157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c3157tll c3157tlr
noncomputable def c3157trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34ff1c3c43f1cfc7ff1
noncomputable def c3157trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fec0c803ec0fb0fe
noncomputable def c3157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3157trl c3157trr
noncomputable def c3157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3157tl c3157tr
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3157t⟩
theorem c3157tll_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157tll.values = true := by
  decide +kernel
theorem c3157tlr_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157tlr.values = true := by
  decide +kernel
theorem c3157tl_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c3157tll c3157tlr (by decide +kernel) c3157tll_closed c3157tlr_closed
theorem c3157trl_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157trl.values = true := by
  decide +kernel
theorem c3157trr_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157trr.values = true := by
  decide +kernel
theorem c3157tr_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3157trl c3157trr (by decide +kernel) c3157trl_closed c3157trr_closed
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3157tl c3157tr (by decide +kernel) c3157tl_closed c3157tr_closed
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 1205460477
noncomputable def c3158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c403103c4fcc3333cccff33ff0cfc0ff0f3c003030c0cf00fc0c0c
noncomputable def c3158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0fecffb03eff3703203fb3cdc3343cd00373f13fc7ff10334fcd
noncomputable def c3158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3158tl c3158tr
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3158t⟩
theorem c3158tl_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tl.values = true := by
  decide +kernel
theorem c3158tr_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tr.values = true := by
  decide +kernel
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3158tl c3158tr (by decide +kernel) c3158tl_closed c3158tr_closed
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 1205468477
noncomputable def c3159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f30cccf333fccffc33f03fc3cf000c0cf00fc0c0c
noncomputable def c3159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c33c3fb03e03f83feff373cd3f37ff1cfc4ff10f37032
noncomputable def c3159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3159tl c3159tr
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3159t⟩
theorem c3159tl_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tl.values = true := by
  decide +kernel
theorem c3159tr_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tr.values = true := by
  decide +kernel
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3159tl c3159tr (by decide +kernel) c3159tl_closed c3159tr_closed
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 1205500477
noncomputable def c3160t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cc0fcd300c8c0fe0c0300f31000c033f00ffc000f1
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3160t⟩
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 2) c3160t.values = true := by
  decide +kernel
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 1205508477
noncomputable def c3161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff10cf303fcc003c43ff0000c033f003fc0300c
noncomputable def c3161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff333ffb30330cfccc3fe300c80f32303f80ffe
noncomputable def c3161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3161tl c3161tr
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3161t⟩
theorem c3161tl_closed : every (GhostNGram.checkLocal c3161M c3161S 2) c3161tl.values = true := by
  decide +kernel
theorem c3161tr_closed : every (GhostNGram.checkLocal c3161M c3161S 2) c3161tr.values = true := by
  decide +kernel
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 2) c3161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3161tl c3161tr (by decide +kernel) c3161tl_closed c3161tr_closed
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 1205532477
noncomputable def c3162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f30cccf333fccffc33f03fc3cf000c0cf00fc0c0c
noncomputable def c3162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cc0fec0cb03ec3fb3fd3ff7ff1cfc4ff10ff7ffd
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3162t⟩
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tl.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tr.values = true := by
  decide +kernel
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 1205540477
noncomputable def c3163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7c3103c4fcc3333cccff33ff0cfc0ff0f3c0030f0c0cf00fc0c0c
noncomputable def c3163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0fecffb03efff703203fb3fdf3f43fdf0f73f13fc7ff133f4ffd
noncomputable def c3163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3163tl c3163tr
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3163t⟩
theorem c3163tl_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163tl.values = true := by
  decide +kernel
theorem c3163tr_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163tr.values = true := by
  decide +kernel
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3163tl c3163tr (by decide +kernel) c3163tl_closed c3163tr_closed
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 1205548477
noncomputable def c3164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030ff0ffc03f000c0cf0f3c33f0
noncomputable def c3164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4fccf3303cccf33fcc
noncomputable def c3164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3164tll c3164tlr
noncomputable def c3164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbffdc0cb3fd3fc7ff10ff4ffd
noncomputable def c3164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccffefff83fec3f8cfef3fb3fe
noncomputable def c3164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3164trl c3164trr
noncomputable def c3164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3164tl c3164tr
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3164t⟩
theorem c3164tll_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tll.values = true := by
  decide +kernel
theorem c3164tlr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tlr.values = true := by
  decide +kernel
theorem c3164tl_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3164tll c3164tlr (by decide +kernel) c3164tll_closed c3164tlr_closed
theorem c3164trl_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164trl.values = true := by
  decide +kernel
theorem c3164trr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164trr.values = true := by
  decide +kernel
theorem c3164tr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3164trl c3164trr (by decide +kernel) c3164trl_closed c3164trr_closed
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3164tl c3164tr (by decide +kernel) c3164tl_closed c3164tr_closed
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 1205572477
noncomputable def c3165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13f33fcc0f30cccf3333ccffc33f03fc3cf000c0cf00fc0c0c
noncomputable def c3165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb032c0fb0fe3ff43fdcff4ff10fc73f1ffc7ffd
noncomputable def c3165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3165tl c3165tr
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3165t⟩
theorem c3165tl_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tl.values = true := by
  decide +kernel
theorem c3165tr_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tr.values = true := by
  decide +kernel
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3165tl c3165tr (by decide +kernel) c3165tl_closed c3165tr_closed
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 1205580477
noncomputable def c3166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13f30cccf333fccffc33f03fc3cf000c0cf00fc0c0c
noncomputable def c3166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cc0fec0cb03ec3fb3fd3ff7ff1cfc4ff10ff7ffd
noncomputable def c3166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3166tl c3166tr
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3166t⟩
theorem c3166tl_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tl.values = true := by
  decide +kernel
theorem c3166tr_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tr.values = true := by
  decide +kernel
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3166tl c3166tr (by decide +kernel) c3166tl_closed c3166tr_closed
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 1208644477
noncomputable def c3167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4ccc00c0c0cf033ccc
noncomputable def c3167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb032cfc4ff1ffc703e
noncomputable def c3167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3167tl c3167tr
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3167t⟩
theorem c3167tl_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tl.values = true := by
  decide +kernel
theorem c3167tr_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tr.values = true := by
  decide +kernel
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3167tl c3167tr (by decide +kernel) c3167tl_closed c3167tr_closed
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 15291844477
noncomputable def c3168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff03f8ff2ffcb0fe0fcb0f1c0cbc0c00c0c0c03c73f2
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3168t⟩
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  decide +kernel
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 8895044477
noncomputable def c3169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c83f2c0cb0f100c80f23c3030ccc3300c00c000c30300f1
noncomputable def c3169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cff3303fccf0fcf3fe30cf0fe3fc80fe0ffb3f3
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3169t⟩
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tl.values = true := by
  decide +kernel
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tr.values = true := by
  decide +kernel
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 15295044477
noncomputable def c3170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff30ccc00c0c0cf033ccc
noncomputable def c3170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fb03e03f8ff2c0c83f2cfcbff2
noncomputable def c3170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3170tll c3170tlr
noncomputable def c3170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffffcccff0fff3f3f3cc3f330cf3fe3ffbffe33ccff3
noncomputable def c3170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3170tl c3170tr
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3170t⟩
theorem c3170tll_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tll.values = true := by
  decide +kernel
theorem c3170tlr_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tlr.values = true := by
  decide +kernel
theorem c3170tl_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3170tll c3170tlr (by decide +kernel) c3170tll_closed c3170tlr_closed
theorem c3170tr_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tr.values = true := by
  decide +kernel
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3170tl c3170tr (by decide +kernel) c3170tl_closed c3170tr_closed
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 21695044477
noncomputable def c3171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb0f1c0c83f2cf30fcc00c0c0c0f300f1
noncomputable def c3171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcff333ffcff30cc3f3c3f83fecffb3f3
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3171t⟩
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tl.values = true := by
  decide +kernel
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tr.values = true := by
  decide +kernel
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 3778276477
noncomputable def c3172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdc0c800d03370cd00c40f100c0c3030330f1
noncomputable def c3172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c00f033f0cf0fcf3f330cc0f3c3ccff3
noncomputable def c3172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3172tl c3172tr
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3172t⟩
theorem c3172tl_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tl.values = true := by
  decide +kernel
theorem c3172tr_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tr.values = true := by
  decide +kernel
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3172tl c3172tr (by decide +kernel) c3172tl_closed c3172tr_closed
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 3778292477
noncomputable def c3173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f032f3c400d30cc0f1c3c4c0c00c3030f030cf1
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3173t⟩
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  decide +kernel
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 3778388477
noncomputable def c3174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0fdc0f40fdc0c80f1c3c4c0c00c0c30c0c403d
noncomputable def c3174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03c0cfc33fff230cf3f2f3c83f23fc8c0f
noncomputable def c3174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3174tl c3174tr
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3174t⟩
theorem c3174tl_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tl.values = true := by
  decide +kernel
theorem c3174tr_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tr.values = true := by
  decide +kernel
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3174tl c3174tr (by decide +kernel) c3174tl_closed c3174tr_closed
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 5077444477
noncomputable def c3175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c00ef3c703230cc0f1c3c4c0c00c3030f030cf1
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3175t⟩
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175t.values = true := by
  decide +kernel
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 8898252477
noncomputable def c3176tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3300c3033c0c3cc3f3000c0330ccc000c
noncomputable def c3176tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3c40cdc3370f13c33f0c03c4cf1
noncomputable def c3176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3176tll c3176tlr
noncomputable def c3176trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3f2cfc8c33ccc80f200cb0320ccb0f2
noncomputable def c3176trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf3fccc0f3c3f0cf
noncomputable def c3176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3176trl c3176trr
noncomputable def c3176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3176tl c3176tr
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3176t⟩
theorem c3176tll_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tll.values = true := by
  decide +kernel
theorem c3176tlr_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tlr.values = true := by
  decide +kernel
theorem c3176tl_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3176tll c3176tlr (by decide +kernel) c3176tll_closed c3176tlr_closed
theorem c3176trl_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176trl.values = true := by
  decide +kernel
theorem c3176trr_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176trr.values = true := by
  decide +kernel
theorem c3176tr_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3176trl c3176trr (by decide +kernel) c3176trl_closed c3176trr_closed
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3176tl c3176tr (by decide +kernel) c3176tl_closed c3176tr_closed
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 8898260477
noncomputable def c3177t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf03334c032cc0cc00f1000c033300c030030d
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c3177t⟩
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177t.values = true := by
  decide +kernel
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 8898276477
noncomputable def c3178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c3178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337cf103370cd03c70f1cc30f0cfc30cf1
noncomputable def c3178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c3178tll c3178tlr
noncomputable def c3178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcf3f230ccf3303cb0f2c0c8332ccc83f2
noncomputable def c3178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfcc3cf0fc03cc0f0c3c0cf
noncomputable def c3178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3178trl c3178trr
noncomputable def c3178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3178tl c3178tr
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3178t⟩
theorem c3178tll_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tll.values = true := by
  decide +kernel
theorem c3178tlr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tlr.values = true := by
  decide +kernel
theorem c3178tl_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c3178tll c3178tlr (by decide +kernel) c3178tll_closed c3178tlr_closed
theorem c3178trl_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178trl.values = true := by
  decide +kernel
theorem c3178trr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178trr.values = true := by
  decide +kernel
theorem c3178tr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3178trl c3178trr (by decide +kernel) c3178trl_closed c3178trr_closed
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3178tl c3178tr (by decide +kernel) c3178tl_closed c3178tr_closed
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 8898292477
noncomputable def c3179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3300c3033c0c3cc3f3000c0330ccc000c
noncomputable def c3179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3c40cdc3370f13c33f0c03c4cf1
noncomputable def c3179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3179tll c3179tlr
noncomputable def c3179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3f2cfc8c33ccc80f200cb0320ccb0f2
noncomputable def c3179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf3fccc0f3c3f0cf
noncomputable def c3179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3179trl c3179trr
noncomputable def c3179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3179tl c3179tr
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3179t⟩
theorem c3179tll_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tll.values = true := by
  decide +kernel
theorem c3179tlr_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tlr.values = true := by
  decide +kernel
theorem c3179tl_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3179tll c3179tlr (by decide +kernel) c3179tll_closed c3179tlr_closed
theorem c3179trl_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179trl.values = true := by
  decide +kernel
theorem c3179trr_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179trr.values = true := by
  decide +kernel
theorem c3179tr_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3179trl c3179trr (by decide +kernel) c3179trl_closed c3179trr_closed
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3179tl c3179tr (by decide +kernel) c3179tl_closed c3179tr_closed
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 8898300477
noncomputable def c3180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30c0cf03000c3fc3ff0c030cf03cc3f300cc003030c3c30ccc3cf0
noncomputable def c3180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc037cf100370f1fcc40f133c7331f0c4331c0c4f0cfc3003130c4f31
noncomputable def c3180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3180tll c3180tlr
noncomputable def c3180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8032c0c8fcd0f373cdff34ccd03370cd3c37c0d0c3730dfc37ccd
noncomputable def c3180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf3c3c0cf333cff33ccccf3cfc80f2c3c83f230ccc0f
noncomputable def c3180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3180trl c3180trr
noncomputable def c3180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3180tl c3180tr
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3180t⟩
theorem c3180tll_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tll.values = true := by
  decide +kernel
theorem c3180tlr_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tlr.values = true := by
  decide +kernel
theorem c3180tl_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3180tll c3180tlr (by decide +kernel) c3180tll_closed c3180tlr_closed
theorem c3180trl_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180trl.values = true := by
  decide +kernel
theorem c3180trr_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180trr.values = true := by
  decide +kernel
theorem c3180tr_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3180trl c3180trr (by decide +kernel) c3180trl_closed c3180trr_closed
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3180tl c3180tr (by decide +kernel) c3180tl_closed c3180tr_closed
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 8898308477
noncomputable def c3181tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb18813853c016204e14f0aa8813853c8aa204e14f0002beb850c000000006000003eb8180000a000143000281387a8
noncomputable def c3181tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22ab01387d8545404e1f6231501387d82aac04e1f6005501387d88c6204e14f0aa8a7f853c8aa29fe14f0b1501387d8
noncomputable def c3181tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1449686959420) c3181tlll c3181tllr
noncomputable def c3181tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb15013ab748c54006add0aab001ab748aac006add0b15001ab748aac9fe1f60aab270cb748aac9c32dd1515001ab74
noncomputable def c3181tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22a8a70f8a9000a9c3e2a4058a70f8a92aa29c3e2a400057032818c5404eadd005561fab740000000ca04000270f915
noncomputable def c3181tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448747445108) c3181tlrl c3181tlrr
noncomputable def c3181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733139142616) c3181tll c3181tlr
noncomputable def c3181trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15157f0f8d98c549c3e3640557f0f8d92c55fc3e364b15270f8d954629c3e2a6318a70f8a901549c3e365515270f8d9
noncomputable def c3181trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22ab0000eea8c540027b8805561f5ee2545404ffb88b150009ee201540000e0800061f238255ac04e3ac95150009ee2
noncomputable def c3181trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2410952063193) c3181trll c3181trlr
noncomputable def c3181trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x156e8000d270154002707c00061f5c1f8aba000349d56e80004838aac0027ba8aab270feea2a8e000120ed6e8000483
noncomputable def c3181trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8aba00275fd56b0009c7755ac04ff1dcaab0009c77000e9c3eb2caaea70fd57b5ba0027f8e2ab0009c77
noncomputable def c3181trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1472772408895) c3181trrl c3181trrr
noncomputable def c3181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471831609066) c3181trl c3181trr
noncomputable def c3181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762531870889) c3181tl c3181tr
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x27e9fe1f5c0138c3ea9c3c0048000), (unpackWindows 15 3 5 0xab5a2ab15568c62a8c4b18c5512aa202c63152a2a2c5402a80028000), c3181t⟩
theorem c3181tlll_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tlll.values = true := by
  decide +kernel
theorem c3181tllr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tllr.values = true := by
  decide +kernel
theorem c3181tll_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1449686959420) c3181tlll c3181tllr (by decide +kernel) c3181tlll_closed c3181tllr_closed
theorem c3181tlrl_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tlrl.values = true := by
  decide +kernel
theorem c3181tlrr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tlrr.values = true := by
  decide +kernel
theorem c3181tlr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448747445108) c3181tlrl c3181tlrr (by decide +kernel) c3181tlrl_closed c3181tlrr_closed
theorem c3181tl_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733139142616) c3181tll c3181tlr (by decide +kernel) c3181tll_closed c3181tlr_closed
theorem c3181trll_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trll.values = true := by
  decide +kernel
theorem c3181trlr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trlr.values = true := by
  decide +kernel
theorem c3181trl_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2410952063193) c3181trll c3181trlr (by decide +kernel) c3181trll_closed c3181trlr_closed
theorem c3181trrl_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trrl.values = true := by
  decide +kernel
theorem c3181trrr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trrr.values = true := by
  decide +kernel
theorem c3181trr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1472772408895) c3181trrl c3181trrr (by decide +kernel) c3181trrl_closed c3181trrr_closed
theorem c3181tr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471831609066) c3181trl c3181trr (by decide +kernel) c3181trl_closed c3181trr_closed
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762531870889) c3181tl c3181tr (by decide +kernel) c3181tl_closed c3181tr_closed
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 8898316477
noncomputable def c3182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c3cc0330ccc0c3000c3030f0c3f30
noncomputable def c3182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc80f2c0cbccd00c8332c337cf103370f1fc300f133c4ccd
noncomputable def c3182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c3182tll c3182tlr
noncomputable def c3182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3f3cf0f333cc3f3fccf3333cccc330fcb3f20ccc0f3
noncomputable def c3182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3ff0f033f30f303c30f3c3f0cf
noncomputable def c3182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3182trl c3182trr
noncomputable def c3182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3182tl c3182tr
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3182t⟩
theorem c3182tll_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tll.values = true := by
  decide +kernel
theorem c3182tlr_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tlr.values = true := by
  decide +kernel
theorem c3182tl_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c3182tll c3182tlr (by decide +kernel) c3182tll_closed c3182tlr_closed
theorem c3182trl_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182trl.values = true := by
  decide +kernel
theorem c3182trr_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182trr.values = true := by
  decide +kernel
theorem c3182tr_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3182trl c3182trr (by decide +kernel) c3182trl_closed c3182trr_closed
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3182tl c3182tr (by decide +kernel) c3182tl_closed c3182tr_closed
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 8898332477
noncomputable def c3183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3300c3033c0c3cc3f3000c0330ccc000c
noncomputable def c3183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf3c40fdc3f70f13c33f0c03c4cf1
noncomputable def c3183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3183tll c3183tlr
noncomputable def c3183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3f2cfc8c33ccc80f200cb0320ccb0f2
noncomputable def c3183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf3fccc0f3c3f0cf
noncomputable def c3183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3183trl c3183trr
noncomputable def c3183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3183tl c3183tr
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3183t⟩
theorem c3183tll_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tll.values = true := by
  decide +kernel
theorem c3183tlr_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tlr.values = true := by
  decide +kernel
theorem c3183tl_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3183tll c3183tlr (by decide +kernel) c3183tll_closed c3183tlr_closed
theorem c3183trl_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183trl.values = true := by
  decide +kernel
theorem c3183trr_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183trr.values = true := by
  decide +kernel
theorem c3183tr_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3183trl c3183trr (by decide +kernel) c3183trl_closed c3183trr_closed
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3183tl c3183tr (by decide +kernel) c3183tl_closed c3183tr_closed
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 8898340477
noncomputable def c3184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400f13c3c7f0f1fccc0300c000c033303ccc3f00c
noncomputable def c3184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033fc032cc0ccc0cf3f3f7fcfdfccf40cfd0f3f4c032
noncomputable def c3184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c3184tl c3184tr
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c3184t⟩
theorem c3184tl_closed : every (GhostNGram.checkLocal c3184M c3184S 2) c3184tl.values = true := by
  decide +kernel
theorem c3184tr_closed : every (GhostNGram.checkLocal c3184M c3184S 2) c3184tr.values = true := by
  decide +kernel
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 2) c3184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c3184tl c3184tr (by decide +kernel) c3184tl_closed c3184tr_closed
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 8898356477
noncomputable def c3185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3300c3033c0c3cc3f3000c0330ccc000c
noncomputable def c3185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdc3c4cf13c33f0c03c7cf1
noncomputable def c3185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c3185tll c3185tlr
noncomputable def c3185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3f230ccf3303cb0f2c0c8332ccc83f2
noncomputable def c3185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cffc3c0cf303fc0f3c3f0cf
noncomputable def c3185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3185trl c3185trr
noncomputable def c3185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3185tl c3185tr
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3185t⟩
theorem c3185tll_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tll.values = true := by
  decide +kernel
theorem c3185tlr_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tlr.values = true := by
  decide +kernel
theorem c3185tl_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c3185tll c3185tlr (by decide +kernel) c3185tll_closed c3185tlr_closed
theorem c3185trl_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185trl.values = true := by
  decide +kernel
theorem c3185trr_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185trr.values = true := by
  decide +kernel
theorem c3185tr_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3185trl c3185trr (by decide +kernel) c3185trl_closed c3185trr_closed
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3185tl c3185tr (by decide +kernel) c3185tl_closed c3185tr_closed
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 8898388477
noncomputable def c3186tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x546204e14f22a8813853c046204e14f000281387a800000000600002800050c000187d2c70008813853c
noncomputable def c3186tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c9fe1f6000b01387d88aac04e1f6151501387d800229fe14f22a8a7f853c045404e1f6231501387d8
noncomputable def c3186tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411759633724) c3186tlll c3186tllr
noncomputable def c3186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9c3e365518a70f8a98c629c3e2a62a8a70f8a900009c3e654008a70f8a904629c3e2a6315013ab74045404eadd1515013ab748c54006add000b270cb740454006add1515001ab748aac006add00000003281
noncomputable def c3186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382406584280) c3186tll c3186tlr
noncomputable def c3186trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8aac0003ba8115013fee2545404ffb895150009ee2002c9c3fb481150009ee28c540027b8800061f33828c55fc3e36405500003820455fc3e365515270f8d98c549c3e3640007f0f8d95455fc3e36416b0138eb2
noncomputable def c3186trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8aba00275fc16b013fc7755ac04ff1dc16b0009c77b5ba0027f8e2ab0009c7755ac00271dc16e813863f8aba000349d56e8000d27b5ba000120e2ab0009eea2a8e000120d56e80004830154002707c003a70fa4f
noncomputable def c3186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471831609066) c3186trl c3186trr
noncomputable def c3186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74397579481) c3186tl c3186tr
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9fa7f802709c3c0048000), (unpackWindows 15 3 5 0xab5816b4556002d18c551882318aa200463152a2a045402a80028000), c3186t⟩
theorem c3186tlll_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tlll.values = true := by
  decide +kernel
theorem c3186tllr_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tllr.values = true := by
  decide +kernel
theorem c3186tll_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411759633724) c3186tlll c3186tllr (by decide +kernel) c3186tlll_closed c3186tllr_closed
theorem c3186tlr_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tlr.values = true := by
  decide +kernel
theorem c3186tl_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382406584280) c3186tll c3186tlr (by decide +kernel) c3186tll_closed c3186tlr_closed
theorem c3186trl_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186trl.values = true := by
  decide +kernel
theorem c3186trr_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186trr.values = true := by
  decide +kernel
theorem c3186tr_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471831609066) c3186trl c3186trr (by decide +kernel) c3186trl_closed c3186trr_closed
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 2) c3186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74397579481) c3186tl c3186tr (by decide +kernel) c3186tl_closed c3186tr_closed
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 8898396477
noncomputable def c3187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ccc3300c3033c0c3cc3f3000c0330ccc000c
noncomputable def c3187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0fd33f7cfd33c7cf1fc300f1c3c40fd
noncomputable def c3187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c3187tll c3187tlr
noncomputable def c3187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfccc333ccccf3c3c83f20ccb33203cb3f2
noncomputable def c3187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf033f0cfffccc0f3c3cccf
noncomputable def c3187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3187trl c3187trr
noncomputable def c3187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3187tl c3187tr
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3187t⟩
theorem c3187tll_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tll.values = true := by
  decide +kernel
theorem c3187tlr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tlr.values = true := by
  decide +kernel
theorem c3187tl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c3187tll c3187tlr (by decide +kernel) c3187tll_closed c3187tlr_closed
theorem c3187trl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187trl.values = true := by
  decide +kernel
theorem c3187trr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187trr.values = true := by
  decide +kernel
theorem c3187tr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3187trl c3187trr (by decide +kernel) c3187trl_closed c3187trr_closed
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3187tl c3187tr (by decide +kernel) c3187tl_closed c3187tr_closed
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 10178260477
noncomputable def c3188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4331ccc4f31f3c0c0c00c0c3033c0031
noncomputable def c3188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f03230cc0cf0f373cd00340cdc334fcd
noncomputable def c3188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3188tl c3188tr
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3188t⟩
theorem c3188tl_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tl.values = true := by
  decide +kernel
theorem c3188tr_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tr.values = true := by
  decide +kernel
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3188tl c3188tr (by decide +kernel) c3188tl_closed c3188tr_closed
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 10178292477
noncomputable def c3189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3033c0c3fc0cf0f3c3ff03cc0330ccc0c3000c3030f0c3f30
noncomputable def c3189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc034cf103c70f1f3c73313cc7f0ccc30f0c0cc7f31
noncomputable def c3189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c3189tll c3189tlr
noncomputable def c3189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0323f37fcdcccbccd0f370cdcc340cd33373cd
noncomputable def c3189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3cff3303cf33cfc8c3333ccf0f
noncomputable def c3189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3189trl c3189trr
noncomputable def c3189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c3189tl c3189tr
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3189t⟩
theorem c3189tll_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tll.values = true := by
  decide +kernel
theorem c3189tlr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tlr.values = true := by
  decide +kernel
theorem c3189tl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c3189tll c3189tlr (by decide +kernel) c3189tll_closed c3189tlr_closed
theorem c3189trl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189trl.values = true := by
  decide +kernel
theorem c3189trr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189trr.values = true := by
  decide +kernel
theorem c3189tr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3189trl c3189trr (by decide +kernel) c3189trl_closed c3189trr_closed
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c3189tl c3189tr (by decide +kernel) c3189tl_closed c3189tr_closed
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 10178340477
noncomputable def c3190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31f3c0c0c00c3c3033c3c31
noncomputable def c3190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33fffdc0c8c330ff73fdf0f4cfdf3f4ffd
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3190t⟩
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tl.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tr.values = true := by
  decide +kernel
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 11477444477
noncomputable def c3191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3b30330ccc8cf320fcc800f1300c8300c000c00c300f030cc32
noncomputable def c3191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3c3fcf3033ccccf0cf3cf3f3cffccfcf3cfcccf0f3ccfccfff3
noncomputable def c3191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c3191tl c3191tr
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c3191t⟩
theorem c3191tl_closed : every (GhostNGram.checkLocal c3191M c3191S 2) c3191tl.values = true := by
  decide +kernel
theorem c3191tr_closed : every (GhostNGram.checkLocal c3191M c3191S 2) c3191tr.values = true := by
  decide +kernel
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 2) c3191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c3191tl c3191tr (by decide +kernel) c3191tl_closed c3191tr_closed
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 16578276477
noncomputable def c3192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f13034c3100c3c3030300f1
noncomputable def c3192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fc0ccc3333cc0ff
noncomputable def c3192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3192tl c3192tr
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3192t⟩
theorem c3192tl_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tl.values = true := by
  decide +kernel
theorem c3192tr_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tr.values = true := by
  decide +kernel
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3192tl c3192tr (by decide +kernel) c3192tl_closed c3192tr_closed
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 16578316477
noncomputable def c3193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d33370f133c7cf1f030c3100c3c3030300f1
noncomputable def c3193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcf3ffcfc0ffc0fc33fc0c8c3300ff33f
noncomputable def c3193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3193tl c3193tr
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3193t⟩
theorem c3193tl_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tl.values = true := by
  decide +kernel
theorem c3193tr_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tr.values = true := by
  decide +kernel
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3193tl c3193tr (by decide +kernel) c3193tl_closed c3193tr_closed
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 21698260477
noncomputable def c3194t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33033303fc0fcd0033403cd300c80031003c433f0000c030300c030000d
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3194t⟩
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194t.values = true := by
  decide +kernel
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 21698300477
noncomputable def c3195t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc0fcd300cb30330c0300f31000c033f00ffc000f1
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3195t⟩
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195t.values = true := by
  decide +kernel
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 21698316477
noncomputable def c3196t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0ff03ccc0cf300fcc0fcd300c8300c000c033f0003c73033
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3196t⟩
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196t.values = true := by
  decide +kernel
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 21698340477
noncomputable def c3197t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0ccc0ff03ff7f0fd0cff4c032fc0f7f031003c433f0000c3f0300c030f0fd
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c3197t⟩
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197t.values = true := by
  decide +kernel
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 21698396477
noncomputable def c3198t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff300cb303303fcc00f1000c033f00c0300ffd
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3198t⟩
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198t.values = true := by
  decide +kernel
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 22981444477
noncomputable def c3199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ffc0c8ff1ffc700e0fc40f1c3c4ccc00c0c0cf3333f1
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3199t⟩
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199t.values = true := by
  decide +kernel
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 22987844477
noncomputable def c3200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303ff032ffc4032c03b3f1c3c43f1f3300303030ccc03c4ff1
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3200t⟩
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200t.values = true := by
  decide +kernel
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 23023044477
noncomputable def c3201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ffc0c8ff1ffc703e0fc40f1c3c4ccc00c0c0cf3333f1
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3201t⟩
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201t.values = true := by
  decide +kernel
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 23032644477
noncomputable def c3202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4ccc00c0c0cf033ccc
noncomputable def c3202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3303ff032cfc4ff1ffc703e
noncomputable def c3202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3202tl c3202tr
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3202t⟩
theorem c3202tl_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tl.values = true := by
  decide +kernel
theorem c3202tr_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tr.values = true := by
  decide +kernel
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3202tl c3202tr (by decide +kernel) c3202tl_closed c3202tr_closed
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 79372477
noncomputable def c3203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703200380cc00c0cf030300f1
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3203t⟩
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203t.values = true := by
  decide +kernel
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 143372477
noncomputable def c3204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f100c40f133300ccc333ccc0030cf0f3c00f000c0c30c3c0c0c
noncomputable def c3204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038003c0cbfcd00c800ecf370cd0f37ff1cfc4ff10334fcd
noncomputable def c3204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3204tl c3204tr
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3204t⟩
theorem c3204tl_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204tl.values = true := by
  decide +kernel
theorem c3204tr_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204tr.values = true := by
  decide +kernel
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3204tl c3204tr (by decide +kernel) c3204tl_closed c3204tr_closed
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 207372477
noncomputable def c3205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c3205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03800300cb032003b3cd3f37ff1cfc4ff10f37fcd
noncomputable def c3205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3205tl c3205tr
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3205t⟩
theorem c3205tl_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tl.values = true := by
  decide +kernel
theorem c3205tr_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tr.values = true := by
  decide +kernel
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3205tl c3205tr (by decide +kernel) c3205tl_closed c3205tr_closed
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 271372477
noncomputable def c3206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703200380cc00c0cf030300f1
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3206t⟩
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  decide +kernel
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 399372477
noncomputable def c3207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703200380cc00c0cf030300f1
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3207t⟩
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207t.values = true := by
  decide +kernel
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 463372477
noncomputable def c3208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf100c703133300ccc333ccc0030cf0f3c00f000c0c30c3c0c0c
noncomputable def c3208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003b00e00c8fcdff370320f340cdc334ff10fc73f1ffc73cd
noncomputable def c3208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3208tl c3208tr
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3208t⟩
theorem c3208tl_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tl.values = true := by
  decide +kernel
theorem c3208tr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tr.values = true := by
  decide +kernel
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3208tl c3208tr (by decide +kernel) c3208tl_closed c3208tr_closed
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 527372477
noncomputable def c3209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c3209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03800300cb032003b3cd3f37ff1cfc4ff10f37fcd
noncomputable def c3209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3209tl c3209tr
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3209t⟩
theorem c3209tl_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209tl.values = true := by
  decide +kernel
theorem c3209tr_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209tr.values = true := by
  decide +kernel
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3209tl c3209tr (by decide +kernel) c3209tl_closed c3209tr_closed
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 591372477
noncomputable def c3210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703200380cc00c0cf030300f1
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3210t⟩
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210t.values = true := by
  decide +kernel
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 719372477
noncomputable def c3211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f133300ccc333ccc0030cf0f3c00f000c0c30c3c0c0c
noncomputable def c3211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038033c0cbfcd00c800ecf370cd0f37ff1cfc4ff10334fcd
noncomputable def c3211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3211tl c3211tr
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3211t⟩
theorem c3211tl_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211tl.values = true := by
  decide +kernel
theorem c3211tr_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211tr.values = true := by
  decide +kernel
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3211tl c3211tr (by decide +kernel) c3211tl_closed c3211tr_closed
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 783372477
noncomputable def c3212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f130c40f133300ccc333cccc030cf0f3c00f000c3c30c3c0c0c
noncomputable def c3212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038033c0cbfcd00c800ecf37ccd0f37ff1cfc4ff13334fcd
noncomputable def c3212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3212tl c3212tr
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3212t⟩
theorem c3212tl_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tl.values = true := by
  decide +kernel
theorem c3212tr_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tr.values = true := by
  decide +kernel
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3212tl c3212tr (by decide +kernel) c3212tl_closed c3212tr_closed
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 847372477
noncomputable def c3213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf03230c800e03300f100c0cf030303cd
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3213t⟩
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  decide +kernel
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 911372477
noncomputable def c3214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c70cc03c4c0c00c0cf0f3c00cc
noncomputable def c3214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cf032cf34fcdff3400e
noncomputable def c3214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3214tl c3214tr
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3214t⟩
theorem c3214tl_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tl.values = true := by
  decide +kernel
theorem c3214tr_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tr.values = true := by
  decide +kernel
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3214tl c3214tr (by decide +kernel) c3214tl_closed c3214tr_closed
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 1039372477
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c330cccf333cf030330f000c00f033c00cc
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cffcdc0c800e0f373cdcfc4ff1ffc4fcd
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 1103372477
noncomputable def c3216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3703200380cc00c0cf030300f1
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3216t⟩
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  decide +kernel
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 1231372477
noncomputable def c3217t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3000380033003cc00f100f34300c000c030f000330c032
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3217t⟩
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 2) c3217t.values = true := by
  decide +kernel
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 287372477
noncomputable def c3218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703200380cc00c0cf030300f1
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3218t⟩
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  decide +kernel
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 543372477
noncomputable def c3219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c038003c0c83cd00c800e03c40cc3330cf000c00f030303f1
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3219t⟩
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219t.values = true := by
  decide +kernel
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 607372477
noncomputable def c3220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3703200380cc00c0cf030300f1
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3220t⟩
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220t.values = true := by
  decide +kernel
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 927372477
noncomputable def c3221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3300f1c3c4c0c00c0cf0f3c00cc
noncomputable def c3221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cc00e3f37fcdc0c8033
noncomputable def c3221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3221tl c3221tr
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3221t⟩
theorem c3221tl_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221tl.values = true := by
  decide +kernel
theorem c3221tr_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221tr.values = true := by
  decide +kernel
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3221tl c3221tr (by decide +kernel) c3221tl_closed c3221tr_closed
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 1183372477
noncomputable def c3222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33320f3703203c43cc3f303f10330c0c3c303f000c0cf03fc0ccc
noncomputable def c3222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3300cc3cecf38c33033830ecc3800ec3cb3f2c03b0ce
noncomputable def c3222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3222tl c3222tr
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3222t⟩
theorem c3222tl_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tl.values = true := by
  decide +kernel
theorem c3222tr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tr.values = true := by
  decide +kernel
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3222tl c3222tr (by decide +kernel) c3222tl_closed c3222tr_closed
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 1247372477
noncomputable def c3223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83cc03c43cd3030f0c00c0cf03fc00cc
noncomputable def c3223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30c380cec3cb3f200383ce
noncomputable def c3223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3223tl c3223tr
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3223t⟩
theorem c3223tl_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tl.values = true := by
  decide +kernel
theorem c3223tr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tr.values = true := by
  decide +kernel
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3223tl c3223tr (by decide +kernel) c3223tl_closed c3223tr_closed
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 111372477
noncomputable def c3224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0300ccc333cf000c303033c0c0c
noncomputable def c3224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03ff3703200fb3cd33c7cf10f34fcd
noncomputable def c3224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3224tl c3224tr
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3224t⟩
theorem c3224tl_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tl.values = true := by
  decide +kernel
theorem c3224tr_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tr.values = true := by
  decide +kernel
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3224tl c3224tr (by decide +kernel) c3224tl_closed c3224tr_closed
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 175372477
noncomputable def c3225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1c0c40f133300ccc333ccc0030cf0f3c00f000c0c30c3c0c0c
noncomputable def c3225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c03c0cbfcd00c803ecf370cd0f37ff1cfc4ff10334fcd
noncomputable def c3225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3225tl c3225tr
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3225t⟩
theorem c3225tl_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tl.values = true := by
  decide +kernel
theorem c3225tr_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tr.values = true := by
  decide +kernel
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3225tl c3225tr (by decide +kernel) c3225tl_closed c3225tr_closed
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 239372477
noncomputable def c3226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f3703200f80cc00c0cf030300f1
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3226t⟩
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226t.values = true := by
  decide +kernel
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 303372477
noncomputable def c3227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300c03ecf37032000c0f1c3c4c0c00c0cf003303cd
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3227t⟩
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227t.values = true := by
  decide +kernel
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 431372477
noncomputable def c3228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc03c70cc30300cc3333cf000330f000c00f033c300c
noncomputable def c3228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300f032ff3403200f83cdcf34ff10fc73f1ffc4fcd
noncomputable def c3228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3228tl c3228tr
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3228t⟩
theorem c3228tl_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tl.values = true := by
  decide +kernel
theorem c3228tr_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tr.values = true := by
  decide +kernel
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3228tl c3228tr (by decide +kernel) c3228tl_closed c3228tr_closed
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 495372477
noncomputable def c3229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c3cdc0c803e03300f100c0cf0303000d
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3229t⟩
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  decide +kernel
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 559372477
noncomputable def c3230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc030f3703200f80cc00c0cf030300f1
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3230t⟩
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  decide +kernel
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 751372477
noncomputable def c3231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f133300ccc333cccc030cf0f3c00f000c3c30c3c0c0c
noncomputable def c3231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33c0cbfcd00c803ecf37ccd0f37ff1cfc4ff13334fcd
noncomputable def c3231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3231tl c3231tr
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3231t⟩
theorem c3231tl_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tl.values = true := by
  decide +kernel
theorem c3231tr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tr.values = true := by
  decide +kernel
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3231tl c3231tr (by decide +kernel) c3231tl_closed c3231tr_closed
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 815372477
noncomputable def c3232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1f0c40f133300ccc333cccc030cf0f3c00f000c3c30c3c0c0c
noncomputable def c3232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33c0cbfcd00c803ecf37ccd0f37ff1cfc4ff13334fcd
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3232t⟩
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tl.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tr.values = true := by
  decide +kernel
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
noncomputable def c3233M : Machine 4 := unpackMachine4 879372477
noncomputable def c3233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33f0cb3cdc0c803ec3c4ccc03c4c0c00c0cf003303cd
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3233t⟩
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233t.values = true := by
  decide +kernel
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 943372477
noncomputable def c3234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03e30cffcdcf34fcdc0cb0f1c3300f1303003033c3cf003303cd
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3234t⟩
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234t.values = true := by
  decide +kernel
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 1071372477
noncomputable def c3235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330f3703200f80cc00c0cf030300f1
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3235t⟩
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  decide +kernel
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 1135372477
noncomputable def c3236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c43f1f3330cc33300f13033cf000330f000c00f033c00cc
noncomputable def c3236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30cf032ff3403200f83cdcf340cd3fc7ff1c334fcd
noncomputable def c3236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3236tl c3236tr
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3236t⟩
theorem c3236tl_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tl.values = true := by
  decide +kernel
theorem c3236tr_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tr.values = true := by
  decide +kernel
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3236tl c3236tr (by decide +kernel) c3236tl_closed c3236tr_closed
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 575372477
noncomputable def c3237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3320f3703203c43cc3f303f10330c0c3c30cf000c00f03fc0ccc
noncomputable def c3237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3030c3fecff8cc303f833eccf803ec3cb3f2c0fb0fe
noncomputable def c3237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3237tl c3237tr
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3237t⟩
theorem c3237tl_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tl.values = true := by
  decide +kernel
theorem c3237tr_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tr.values = true := by
  decide +kernel
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3237tl c3237tr (by decide +kernel) c3237tl_closed c3237tr_closed
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 639372477
noncomputable def c3238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83cc03c43cd3030f0c00c0cf03fc00cc
noncomputable def c3238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0030c0c0c30cf80fec3cb3f200f83fe
noncomputable def c3238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3238tl c3238tr
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3238t⟩
theorem c3238tl_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238tl.values = true := by
  decide +kernel
theorem c3238tr_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238tr.values = true := by
  decide +kernel
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3238tl c3238tr (by decide +kernel) c3238tl_closed c3238tr_closed
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 1215372477
noncomputable def c3239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f343cc3f300f130300cc00c0cf00fc0ccc
noncomputable def c3239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcf3fe03cccf303fb0fe0fc803ec0f83fe
noncomputable def c3239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3239tl c3239tr
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3239t⟩
theorem c3239tl_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tl.values = true := by
  decide +kernel
theorem c3239tr_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tr.values = true := by
  decide +kernel
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3239tl c3239tr (by decide +kernel) c3239tl_closed c3239tr_closed
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 1279372477
noncomputable def c3240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0fec0c803e0ff83cc03c4c0c00c0cf003303cd
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3240t⟩
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240t.values = true := by
  decide +kernel
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 2580477
noncomputable def c3241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800d03343cd303003100c0c3033c00f1
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3241t⟩
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241t.values = true := by
  decide +kernel
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 1295388477
noncomputable def c3242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f03203380f100c0cf030303cd
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3242t⟩
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242t.values = true := by
  decide +kernel
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 7695388477
noncomputable def c3243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f03203380f100c0cf030303cd
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3243t⟩
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243t.values = true := by
  decide +kernel
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 21775388477
noncomputable def c3244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03203380f100c0cf030303cd
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3244t⟩
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244t.values = true := by
  decide +kernel
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 23055388477
noncomputable def c3245tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf303ff00c03033f0000c030f000fc00ff0
noncomputable def c3245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc800f2303c80fcd003c40ff100f34c032
noncomputable def c3245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c3245tll c3245tlr
noncomputable def c3245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fff03ff03fff00ffc00fc00ff00ffccfce30f380fce303380ff233fc800ce00f38003f
noncomputable def c3245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c3245tl c3245tr
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3245t⟩
theorem c3245tll_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245tll.values = true := by
  decide +kernel
theorem c3245tlr_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245tlr.values = true := by
  decide +kernel
theorem c3245tl_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c3245tll c3245tlr (by decide +kernel) c3245tll_closed c3245tlr_closed
theorem c3245tr_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245tr.values = true := by
  decide +kernel
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c3245tl c3245tr (by decide +kernel) c3245tl_closed c3245tr_closed
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 543388477
noncomputable def c3246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c83f13f300f10f34c0c3c30cf000c00f03fc0ccc
noncomputable def c3246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0c0030f3b3ce300f30e033800ec3cb3f2c03b0ce
noncomputable def c3246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3246tl c3246tr
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3246t⟩
theorem c3246tl_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tl.values = true := by
  decide +kernel
theorem c3246tr_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tr.values = true := by
  decide +kernel
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3246tl c3246tr (by decide +kernel) c3246tl_closed c3246tr_closed
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 607388477
noncomputable def c3247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030f38003cfcb332c3c80ce0f34f0c03c4ff000c0cf03033032
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3247t⟩
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247t.values = true := by
  decide +kernel
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 1183388477
noncomputable def c3248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370323f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c3248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf330f3b3ce30cf30e033b3f203cb0f2c03b0ce
noncomputable def c3248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3248tl c3248tr
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3248t⟩
theorem c3248tl_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tl.values = true := by
  decide +kernel
theorem c3248tr_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tr.values = true := by
  decide +kernel
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3248tl c3248tr (by decide +kernel) c3248tl_closed c3248tr_closed
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 1247388477
noncomputable def c3249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cc0cec3cb3f20f3b03203c43cd303003033c0ff03c33332
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3249t⟩
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249t.values = true := by
  decide +kernel
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 1327388477
noncomputable def c3250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0300f1c3c7cf000c303033c0c0c
noncomputable def c3250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3fbfcd0f373cd3f37032
noncomputable def c3250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3250tl c3250tr
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3250t⟩
theorem c3250tl_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tl.values = true := by
  decide +kernel
theorem c3250tr_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tr.values = true := by
  decide +kernel
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3250tl c3250tr (by decide +kernel) c3250tl_closed c3250tr_closed
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 3887388477
noncomputable def c3251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03203f80f100c0cf030303cd
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3251t⟩
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251t.values = true := by
  decide +kernel
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 23087388477
noncomputable def c3252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff03203f80f100c0cf030303cd
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3252t⟩
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252t.values = true := by
  decide +kernel
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 575388477
noncomputable def c3253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320cc83f13f300f10f34c0c3c30cf000c00f03fc0ccc
noncomputable def c3253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0c0c30ffb3fe330f33e03fb03ec3cb3f20cfb0fe
noncomputable def c3253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3253tl c3253tr
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3253t⟩
theorem c3253tl_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253tl.values = true := by
  decide +kernel
theorem c3253tr_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253tr.values = true := by
  decide +kernel
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3253tl c3253tr (by decide +kernel) c3253tl_closed c3253tr_closed
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 639388477
noncomputable def c3254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0030c0c0fec3cb3f20ffb03203c43cd303003033c0ff03c33332
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3254t⟩
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254t.values = true := by
  decide +kernel
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 1215388477
noncomputable def c3255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3f300f10fc4c0c00c0cf00fc0ccc
noncomputable def c3255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fe0fcb03e03f83fe
noncomputable def c3255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3255tl c3255tr
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3255t⟩
theorem c3255tl_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tl.values = true := by
  decide +kernel
theorem c3255tr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tr.values = true := by
  decide +kernel
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3255tl c3255tr (by decide +kernel) c3255tl_closed c3255tr_closed
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 1279388477
noncomputable def c3256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0c80fe0ff80f100c0cf030303cd
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3256t⟩
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256t.values = true := by
  decide +kernel
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 1288996477
noncomputable def c3257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c43f100c4cccf3300f10030cf0f3c00f000c0c30c3c0c0c
noncomputable def c3257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc038032c0c800f3f343cdcf340cd3fc7ff1c337fcd
noncomputable def c3257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3257tl c3257tr
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3257t⟩
theorem c3257tl_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257tl.values = true := by
  decide +kernel
theorem c3257tr_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257tr.values = true := by
  decide +kernel
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3257tl c3257tr (by decide +kernel) c3257tl_closed c3257tr_closed
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 1320996477
noncomputable def c3258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c43f130c4cccf3300f10030cf0f3c00f000c3c30c3c0c0c
noncomputable def c3258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc0f8032c0cb00f3f343cdcf34ccd3fc7ff1f337fcd
noncomputable def c3258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3258tl c3258tr
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3258t⟩
theorem c3258tl_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tl.values = true := by
  decide +kernel
theorem c3258tr_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tr.values = true := by
  decide +kernel
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3258tl c3258tr (by decide +kernel) c3258tl_closed c3258tr_closed
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 2626596477
noncomputable def c3259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f37032000c0f100c0cf0303000d
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3259t⟩
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259t.values = true := by
  decide +kernel
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 2690596477
noncomputable def c3260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033f03203343cd000c03103c4cf000c0c30303000d
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3260t⟩
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260t.values = true := by
  decide +kernel
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 2818596477
noncomputable def c3261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f37032000c0f100c0cf0303000d
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3261t⟩
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  decide +kernel
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 2946596477
noncomputable def c3262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f37032000c0f100c0cf0303000d
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3262t⟩
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  decide +kernel
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 3010596477
noncomputable def c3263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033f03203343cd000c03103c4cf000c0c30303000d
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3263t⟩
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  decide +kernel
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 3138596477
noncomputable def c3264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f37032000c0f100c0cf0303000d
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3264t⟩
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  decide +kernel
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 3266596477
noncomputable def c3265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033f03203343cd00cc03103c4cf000c0c30303000d
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3265t⟩
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265t.values = true := by
  decide +kernel
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 3330596477
noncomputable def c3266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34c3103c70f133c0c0c00c0c30f0c0031
noncomputable def c3266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00cc00fc03f3cdc334ccd0f37032
noncomputable def c3266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3266tl c3266tr
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3266t⟩
theorem c3266tl_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tl.values = true := by
  decide +kernel
theorem c3266tr_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tr.values = true := by
  decide +kernel
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3266tl c3266tr (by decide +kernel) c3266tl_closed c3266tr_closed
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 3458596477
noncomputable def c3267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf370f10034c0c00c0cf0f3c00f1
noncomputable def c3267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc33033c0333f37fcdc0c8c33
noncomputable def c3267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3267tl c3267tr
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3267t⟩
theorem c3267tl_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tl.values = true := by
  decide +kernel
theorem c3267tr_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tr.values = true := by
  decide +kernel
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3267tl c3267tr (by decide +kernel) c3267tl_closed c3267tr_closed
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 3650596477
noncomputable def c3268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3703200cc0f100c0cf0303000d
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3268t⟩
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268t.values = true := by
  decide +kernel
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 3778596477
noncomputable def c3269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0f3c0c80330fcc0cd03c400d303003030c0cf000c43cd
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3269t⟩
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269t.values = true := by
  decide +kernel
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 3848996477
noncomputable def c3270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c7ccc00c70f13030cf0f3c00f000c0c30c3c0ccc
noncomputable def c3270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc03b032003800fff373cd3f370cdffc40cd0f34032
noncomputable def c3270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3270tl c3270tr
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3270t⟩
theorem c3270tl_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tl.values = true := by
  decide +kernel
theorem c3270tr_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tr.values = true := by
  decide +kernel
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3270tl c3270tr (by decide +kernel) c3270tl_closed c3270tr_closed
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
noncomputable def c3271M : Machine 4 := unpackMachine4 3880996477
noncomputable def c3271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c7ccc30c70f13030cf0f3c00f000c3c30c3c0ccc
noncomputable def c3271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc0fb03200fb00fff373cd3f37ccdffc4ccd0f34032
noncomputable def c3271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3271tl c3271tr
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3271t⟩
theorem c3271tl_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tl.values = true := by
  decide +kernel
theorem c3271tr_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tr.values = true := by
  decide +kernel
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3271tl c3271tr (by decide +kernel) c3271tl_closed c3271tr_closed
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 5186596477
noncomputable def c3272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8003003c0f100c0cf030303cd
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3272t⟩
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  decide +kernel
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 5250596477
noncomputable def c3273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f37032000c03103c4cf000c0c3030300cd
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3273t⟩
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273t.values = true := by
  decide +kernel
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 5378596477
noncomputable def c3274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8003003c0f100c0cf030303cd
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3274t⟩
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274t.values = true := by
  decide +kernel
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 5506596477
noncomputable def c3275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8003003c0f100c0cf030303cd
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3275t⟩
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275t.values = true := by
  decide +kernel
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 5570596477
noncomputable def c3276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f37032000c03103c4cf000c0c3030300cd
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3276t⟩
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  decide +kernel
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 5698596477
noncomputable def c3277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8003003c0f100c0cf030303cd
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3277t⟩
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277t.values = true := by
  decide +kernel
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 5826596477
noncomputable def c3278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3cdc0c803330300f100c0c3033c00cd
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3278t⟩
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  decide +kernel
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 5890596477
noncomputable def c3279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003f00fc0c83cdcf34033c3c4c3103c4cf000c3c303030ccd
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3279t⟩
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  decide +kernel
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 6018596477
noncomputable def c3280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370f10f34c0c00c0cf0f3c00f1
noncomputable def c3280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cc33ff3703200cfc33
noncomputable def c3280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3280tl c3280tr
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3280t⟩
theorem c3280tl_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tl.values = true := by
  decide +kernel
theorem c3280tr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tr.values = true := by
  decide +kernel
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3280tl c3280tr (by decide +kernel) c3280tl_closed c3280tr_closed
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 6210596477
noncomputable def c3281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8033003c0f100c0cf030303cd
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3281t⟩
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281t.values = true := by
  decide +kernel
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 6338596477
noncomputable def c3282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf03cc3f3003c3cdc0c8c0c00c0cf003c4033
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3282t⟩
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  decide +kernel
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 7682596477
noncomputable def c3283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfc3cb032cccb3f203c4c0c3c30cf000c03303fc03cd
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3283t⟩
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  decide +kernel
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 8962596477
noncomputable def c3284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3cdc0c833100c0cf030300f1
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3284t⟩
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  decide +kernel
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 10248996477
noncomputable def c3285tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150754f36000280076a045b6001db400029d5340c000000006000001d53180000a000103116d8000a1c
noncomputable def c3285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa9e5e840002a63281000003b6055ef79d534647bd0754f3600579d534642bde754d1900000003281
noncomputable def c3285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752723770584) c3285tll c3285tlr
noncomputable def c3285tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x45a0001d4ddef400eab4e0020001d4dc05400eab4e2a2c03aa709e8b00ea9c22bd003aad3adba00003827a2c03b61b405400003827a2c001f6a4af7aa797a17bdea9e5e84a8b0007da92a2c03b61b400000ea9c2
noncomputable def c3285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23532640161) c3285tl c3285tr
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3aa603a80038000), (unpackWindows 11 3 5 0x8b6de8b15167bde57bc057bde82bd002a00028000), c3285t⟩
theorem c3285tll_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tll.values = true := by
  decide +kernel
theorem c3285tlr_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tlr.values = true := by
  decide +kernel
theorem c3285tl_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752723770584) c3285tll c3285tlr (by decide +kernel) c3285tll_closed c3285tlr_closed
theorem c3285tr_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tr.values = true := by
  decide +kernel
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23532640161) c3285tl c3285tr (by decide +kernel) c3285tl_closed c3285tr_closed
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 10280996477
noncomputable def c3286tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4572001db22d5c800091c000a001da800029d5140c000000006000001d51180000a000103115c800091c
noncomputable def c3286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2a001f2a40002a23281000003b5c56d6b1d51b5401507546d50a8b1d51b5445ac7546d500000003281
noncomputable def c3286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3117206763208) c3286tll c3286tlr
noncomputable def c3286trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2a03aa2eab990000382000003aa2ead6a80ed765b5aa001f2a4a8a80ed76545aa03b5d940540000382
noncomputable def c3286trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb55c001d4dc0070007537455c001d4dd16b00eaac6b5aa03aa2e805400eaac62a2c03aab1ad6b00eaac6
noncomputable def c3286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196820441274) c3286trl c3286trr
noncomputable def c3286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196819512489) c3286tl c3286tr
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3aa203a80038000), (unpackWindows 11 3 5 0x16ae515cdad645ac545ad6aa2d52a2a02a00028000), c3286t⟩
theorem c3286tll_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tll.values = true := by
  decide +kernel
theorem c3286tlr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tlr.values = true := by
  decide +kernel
theorem c3286tl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3117206763208) c3286tll c3286tlr (by decide +kernel) c3286tll_closed c3286tlr_closed
theorem c3286trl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286trl.values = true := by
  decide +kernel
theorem c3286trr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286trr.values = true := by
  decide +kernel
theorem c3286tr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196820441274) c3286trl c3286trr (by decide +kernel) c3286trl_closed c3286trr_closed
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196819512489) c3286tl c3286tr (by decide +kernel) c3286tl_closed c3286tr_closed
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 11650596477
noncomputable def c3287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0320c0c0f100c0cf030303cd
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3287t⟩
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287t.values = true := by
  decide +kernel
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 11778596477
noncomputable def c3288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0030c0c0c303c43cd00c0cf03033032
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3288t⟩
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288t.values = true := by
  decide +kernel
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 11906596477
noncomputable def c3289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfcfcb332c3c83030f34f0c03c4ff000c0cf03033032
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3289t⟩
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289t.values = true := by
  decide +kernel
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 11970596477
noncomputable def c3290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334f0c00c40f133c0ff000c0c303cc0c0c
noncomputable def c3290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cfcfc8003c0cb332c3c8303
noncomputable def c3290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3290tl c3290tr
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3290t⟩
theorem c3290tl_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290tl.values = true := by
  decide +kernel
theorem c3290tr_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290tr.values = true := by
  decide +kernel
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3290tl c3290tr (by decide +kernel) c3290tl_closed c3290tr_closed
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 12098596477
noncomputable def c3291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0c0c0cfcfcb332c3c80030f34f0c03c4ff000c0cf03033032
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3291t⟩
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  decide +kernel
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 12226596477
noncomputable def c3292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0320ccc0f100c0cf030303cd
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3292t⟩
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  decide +kernel
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 12290596477
noncomputable def c3293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4c0c00c0cf0f3c3c0c
noncomputable def c3293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff33033c3333f37fcdc0c8f33
noncomputable def c3293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3293tl c3293tr
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3293t⟩
theorem c3293tl_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tl.values = true := by
  decide +kernel
theorem c3293tr_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tr.values = true := by
  decide +kernel
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3293tl c3293tr (by decide +kernel) c3293tl_closed c3293tr_closed
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 12418596477
noncomputable def c3294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330ccfcdff3703230300f100c0cf0f3c03cd
noncomputable def c3294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0ff03c0cf33cfcf30cccf33fccc00f
noncomputable def c3294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3294tl c3294tr
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3294t⟩
theorem c3294tl_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294tl.values = true := by
  decide +kernel
theorem c3294tr_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294tr.values = true := by
  decide +kernel
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3294tl c3294tr (by decide +kernel) c3294tl_closed c3294tr_closed
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 12610596477
noncomputable def c3295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfcfcb332c3c83330f34f0c03c4ff000c0cf03033032
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3295t⟩
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295t.values = true := by
  decide +kernel
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 12738596477
noncomputable def c3296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f3033c333c3cb3f203cf03203c43cd303003033c0ff03c33332
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3296t⟩
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296t.values = true := by
  decide +kernel
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 14082596477
noncomputable def c3297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f37032303003033c00f1
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3297t⟩
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297t.values = true := by
  decide +kernel
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
