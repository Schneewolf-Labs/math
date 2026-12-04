import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c0M : Machine 4 := unpackMachine4 423053537
noncomputable def c0tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0cf0f3c3c3000c303030c00f0
noncomputable def c0tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c43fccff00fcffc003cc0f30fc
noncomputable def c0tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c0tll c0tlr
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ccfe3ff8c3eff37c02f0f83cd3337ccdf034cf1f3c43f10334fcd
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c0t⟩
theorem c0tll_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tll.values = true := by
  decide +kernel
theorem c0tlr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tlr.values = true := by
  decide +kernel
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c0tll c0tlr (by decide +kernel) c0tll_closed c0tlr_closed
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 423093237
noncomputable def c1tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c003c0c0f0f03c0f030000c0c030f00c3f030
noncomputable def c1tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f13c0c7f031003c4f30cfc030030c0cc33f30c
noncomputable def c1tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c1tll c1tlr
noncomputable def c1trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd3c037f00d0c334f3f1fc3c403f10cfc7f3f1
noncomputable def c1trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000cf0fefc3fbf03efc008303e3c0f830fe
noncomputable def c1tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1trl c1trr
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1t⟩
theorem c1tll_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tll.values = true := by
  decide +kernel
theorem c1tlr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tlr.values = true := by
  decide +kernel
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c1tll c1tlr (by decide +kernel) c1tll_closed c1tlr_closed
theorem c1trl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1trl.values = true := by
  decide +kernel
theorem c1trr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1trr.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1trl c1trr (by decide +kernel) c1trl_closed c1trr_closed
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 423093257
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc30f0310cc33330c3cc33030c30c33f030000c0f03000c33c30c
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303ef000ff0cdfc008303e0c33730cdc03c4c0f1f03c4f0cd
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 423093297
noncomputable def c3tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c3ccc3f33000c300330000c0f030fc0c03330
noncomputable def c3tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf1fc3c40cf13f3c400f1fcc30f031fc0c4f0f1
noncomputable def c3tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c3tll c3tlr
noncomputable def c3trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03eff337f0020c0f83ccd3c337f0cd03334fccd
noncomputable def c3trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf330c0cc33330cc0c3fccfbc0030030fc0c3
noncomputable def c3tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c3trl c3trr
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c3t⟩
theorem c3tll_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tll.values = true := by
  decide +kernel
theorem c3tlr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tlr.values = true := by
  decide +kernel
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c3tll c3tlr (by decide +kernel) c3tll_closed c3tlr_closed
theorem c3trl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trl.values = true := by
  decide +kernel
theorem c3trr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trr.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c3trl c3trr (by decide +kernel) c3trl_closed c3trr_closed
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 423093337
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001880ca04ab6a2f4bb82adb4bd2ee005580002812aca0022e60002a2f2c2c000000006000004b1018000017962050002d2f2c2c
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b5d7a5e92cab6d2f2762594c000100d6d70117a4b000a0001638002cb1058e01577a5e4d4055de586c12aca0000c08ab6a2f2762
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22952376597) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f2c5e97022f4bd117a52f245e52c400040000), (unpackWindows 5 3 5 0x156d015655940028000), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22952376597) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 423093357
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59c328101560455c54ab8cab2ab001560000a040000003281000a8abacb0002caaeb2c000000006000003ace1802aca0022a60ab8a2b2ab0
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c5959564ecab8caae65a594c000100d716011593b000a0001638002bace58e0157575a2e4055d6557452aca0000c08ab8a2ae65a
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90007317) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2aeb5655022b2ac91593ace955c8ab80040000), (unpackWindows 5 3 5 0x1571015655940028000), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90007317) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 423093437
noncomputable def c6tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f00ffc3f0f00cfc0f3f003cc030f0000c0f030fc0c0f0f0
noncomputable def c6tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3cffcf3f33c03cf03f3c00cf0333cfffc0f03cfc0f0f33c
noncomputable def c6tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c6tll c6tlr
noncomputable def c6trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd3cf34f0cdfc33403cd3ffc7f00d003c40cf13cfc430cd
noncomputable def c6trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffef000c3f3efc3fbf3fefff37f00203f343fcd3ff34303e
noncomputable def c6tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c6trl c6trr
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c6t⟩
theorem c6tll_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tll.values = true := by
  decide +kernel
theorem c6tlr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tlr.values = true := by
  decide +kernel
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c6tll c6tlr (by decide +kernel) c6tll_closed c6tlr_closed
theorem c6trl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trl.values = true := by
  decide +kernel
theorem c6trr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6trr.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c6trl c6trr (by decide +kernel) c6trl_closed c6trr_closed
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 423093457
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7f33c3c0c7f03100cf0333c000c0f030fc0c0f33c
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000c303e3c0fbf03e3c337f0cd3c3c7f0f10c337f002
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 423093497
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13ccf3f33c3c0c4033c000c0f030fc0c0333c
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30c30c33c30c303e3c337f0cdfc00bc003
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 423093537
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1560000a04002b2acaac000b0ab2ab0002a270aac00015655e500004e157940000000060000032af18000010abc600ab28008998
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16530000403000a0001638002b2af58e000b0abd638055ce1563d0001578ca040558113815015756558f4ab28000302
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x270ad595022689c2157b2af8558cab00040000), (unpackWindows 4 3 5 0x15655940028000), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 423093557
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c40cf1003c4f031fc0c4f0f13ccf0033c0ccf3f030000c0f03000cc3f33c
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccfbc003fc0fbf0020c0f8333e3f3340ccd0f334f0cdff3c430cdfc337fccd
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1703101217
noncomputable def c11tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c433100c703130c4f30fcc3c3000c0c300cc00f0
noncomputable def c11tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0373f1003700dc3c7cf13cc7f3103c43f1
noncomputable def c11tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c11tll c11tlr
noncomputable def c11trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0bccd300bc0203370cdcc34f0dfc34ccd
noncomputable def c11trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3f003cc0f0c33cfbf3ef308c3ef0f8cfe
noncomputable def c11tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c11trl c11trr
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c11t⟩
theorem c11tll_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tll.values = true := by
  decide +kernel
theorem c11tlr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tlr.values = true := by
  decide +kernel
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c11tll c11tlr (by decide +kernel) c11tll_closed c11tlr_closed
theorem c11trl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11trl.values = true := by
  decide +kernel
theorem c11trr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11trr.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c11trl c11trr (by decide +kernel) c11trl_closed c11trr_closed
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 423109217
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33430f13c3c7f0f13c0c7f031000c0f030fc0c000f1
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000c333e3ccfbf33e3c0fbf03efc337f0020c0f8033e
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1703117217
noncomputable def c13tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf031003c0c0f0f03c0f030000c0c030f00c3f030
noncomputable def c13tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d0cfc4f3f1fcfc7f0f1003c430f13c3c403f1
noncomputable def c13tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c13tll c13tlr
noncomputable def c13trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fe3c0fbf03e0c3fbf0020c334f0cdfc334303e
noncomputable def c13trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3c330f3cc3ff00ff000c300f3c03c030f
noncomputable def c13tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c13trl c13trr
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c13t⟩
theorem c13tll_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tll.values = true := by
  decide +kernel
theorem c13tlr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tlr.values = true := by
  decide +kernel
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c13tll c13tlr (by decide +kernel) c13tll_closed c13tlr_closed
theorem c13trl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trl.values = true := by
  decide +kernel
theorem c13trr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13trr.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c13trl c13trr (by decide +kernel) c13trl_closed c13trr_closed
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 2983117217
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c337f0cdf03c430cdcc33400f1c03c7f030000c0f0303c0c4c0f1
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3fc30f0cc3f330f00c3f030f0c0fb303ef000cc30f
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 4263117217
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3080002fc008f0cd0c33730cdfc334c0f1003c700f1fc0c00030c00c0f0303c0c7c0f1
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc3f330f3cc3fc30fc0c3cc30f0cc3f000ff000c000fcc0f8c0c2f0308303e0000c030f
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 5543117217
noncomputable def c16tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c4f031fc0c4f330f0cc03330fccc3fc30f30c0fc30fc0c00030f00c0f030030c00330
noncomputable def c16tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccd0f334fccdfc33430cd3c3340ccd3f3c7f0f1033c400f13ccc7f3313c3c7fcf1
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c16tll c16tlr
noncomputable def c16trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c0fcc0300c0fc003fccfb0003c300ffc3efc0f83c3eff30bfc02fcc0bf0c20c0f8333e
noncomputable def c16trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30f0cc3cf30f00c3fc00ff303fc30f3330c0cc3c330cc0c30030f00c3f030fccc3
noncomputable def c16tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246531) c16trl c16trr
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0x3f3c3f00), c16t⟩
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tll.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlr.values = true := by
  decide +kernel
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16trl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trl.values = true := by
  decide +kernel
theorem c16trr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trr.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246531) c16trl c16trr (by decide +kernel) c16trl_closed c16trr_closed
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 9383117217
noncomputable def c17tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c4c31f0c4f3000c0c30f0c3f30
noncomputable def c17tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023337ccd300bc0df3c400d30340cd
noncomputable def c17tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c17tll c17tlr
noncomputable def c17trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcf8003c00fc3efc0bcc230f8f3e
noncomputable def c17trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc0fc30c00fc03fc0f
noncomputable def c17tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c17trl c17trr
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c17t⟩
theorem c17tll_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tll.values = true := by
  decide +kernel
theorem c17tlr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tlr.values = true := by
  decide +kernel
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c17tll c17tlr (by decide +kernel) c17tll_closed c17tlr_closed
theorem c17trl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17trl.values = true := by
  decide +kernel
theorem c17trr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17trr.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c17trl c17trr (by decide +kernel) c17trl_closed c17trr_closed
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 10663117217
noncomputable def c18tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c4f3000c0c30f0c3f30
noncomputable def c18tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080023008ccd03c7cf10337ccd
noncomputable def c18tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c18tll c18tlr
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3f00fcc0f0c30c3f003fcf8003f0fbcc200f8c3e3cf8303
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c18t⟩
theorem c18tll_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tll.values = true := by
  decide +kernel
theorem c18tlr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tlr.values = true := by
  decide +kernel
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c18tll c18tlr (by decide +kernel) c18tll_closed c18tlr_closed
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 11943117217
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156cc45954000390328101560445854055b24eaa12aeb166236005580002810000000060000049c81802aca00222600000003281
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d6d88b312c002a22c92f000b88b24bd75b222cc4b594c000100c000324e403000a0001638002c9c858e2aeb164ace80004592717
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497026) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22cc459266220445927622c445927200040000), (unpackWindows 5 3 5 0x1575015655940028000), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497026) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 15783117217
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33430f13c3c7f0f13c0c7f031000c0f030fc0c000f1
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfc033f0ccfcf33f3c0fbf03efc337f0020c0fbc003
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 22183117217
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf337c020334cf1f3c4ccdfcc7f30f0c7c3000c0c303cc00f1
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cff0c3c0ff33f0c0ff3ec00fc3ef308c3e3cfb303
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 23463117217
noncomputable def c22tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037f3103c7cf13cc3f3000c0c30f0c3c31
noncomputable def c22tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2f00bf020308ccd3c37f0d0337ccd
noncomputable def c22tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c22tll c22tlr
noncomputable def c22trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333fbcfec00ff3e30fbc3e3cf80fe
noncomputable def c22trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3fc30c03fc0ffc3f
noncomputable def c22tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c22trl c22trr
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c22t⟩
theorem c22tll_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tll.values = true := by
  decide +kernel
theorem c22tlr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tlr.values = true := by
  decide +kernel
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c22tll c22tlr (by decide +kernel) c22tll_closed c22tlr_closed
theorem c22trl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22trl.values = true := by
  decide +kernel
theorem c22trr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22trr.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c22trl c22trr (by decide +kernel) c22trl_closed c22trr_closed
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 24743117217
noncomputable def c23tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15769bea8405581116150156c9bea84055be6faa101560000a040000003281000000006000004de81802aca00222600003d03281
noncomputable def c23tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000163975cbed6b4d5d736b5ad34ab280003025d73165ad3575ccdf6b4d5d72c9bed3575cbe6fb4d5d7369bed3575cb2d6b4d
noncomputable def c23tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1605414079309) c23tll c23tlr
noncomputable def c23trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x137cde5c000326f4030000f9bd00c00045937972aeafb4f2f8abadad3cbe2aeb164f2f8abacdf3cbe2aeacb4f2f96530000403
noncomputable def c23trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xabadad69e72aeb37da79cabab2d69e72aeafb5a79c055dad37d7000b69be6bc055b2d37d70156fb4df5cabac5969e7
noncomputable def c23tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 706922927) c23trl c23trr
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752780686) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x2d6b3ed665ad37da2cb5ad37da6cb4e6f9c593022369bdf37b26f445937a00040000), (unpackWindows 5 3 5 0x1575015655940028000), c23t⟩
theorem c23tll_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tll.values = true := by
  decide +kernel
theorem c23tlr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tlr.values = true := by
  decide +kernel
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1605414079309) c23tll c23tlr (by decide +kernel) c23tll_closed c23tlr_closed
theorem c23trl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trl.values = true := by
  decide +kernel
theorem c23trr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trr.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 706922927) c23trl c23trr (by decide +kernel) c23trl_closed c23trr_closed
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752780686) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 423133537
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c300fc00fc
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffb003f008c3e33f8cfdf3f7c3d03c43f103f7ffd
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 11943157217
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f000fc0230fb00333f40f103f7c3000c0c30f0c7cfd
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 24743157217
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5e7b3bc777579ea1b3ddd01571bc7284055cef1ca15e7b1bc777400000032810001140ca04ab28008a98000000006000005e2818001560000a040558115795
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13bc500c0005e378972af3f9dfb19653000040300011bc500c002de2858e2af378dfb18ab280003025e7b7fcf77579efff3ddd000a0001638abcb677ec6
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1623153655261) c26tll c26tlr
noncomputable def c26trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcf76dffff3f3dddffffcfcf7686fff3f3ddc6fffcfcf773bfff3f3ddb677fc7cf77f9dff1c055810d9bf000b3bc6ebc002a1b3bafcf7778dff1f3dd810dfcf
noncomputable def c26trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabcdff3bf72af3ffcefdd79edfff9ef5e7bfffe7bcabcb7f3bf75e7b1bfe7bd79eceff9ef2ade0021b5c055fe778e75e7a86fe7bd79eb7ff9ef
noncomputable def c26tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3564285984719) c26trl c26trr
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57112727) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1fffefffb7ff9dff1bfd0dffe776cef78dfff9dff36fe686ce778c6f1021b78a00040000), (unpackWindows 6 3 5 0x179e9579015655940028000), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1623153655261) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26trl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trl.values = true := by
  decide +kernel
theorem c26trr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trr.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3564285984719) c26trl c26trr (by decide +kernel) c26trl_closed c26trr_closed
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57112727) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 423173237
noncomputable def c27tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ff0003300c0fc33f000c0c30f0c0ff0
noncomputable def c27tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff33c3103c73cc3333ccc0f30fcc
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c27tll c27tlr
noncomputable def c27trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7c3dcfc4ff1ffc40fd
noncomputable def c27trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f3f8ffefff8c3e3ff7ffdf008cfe
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c27t⟩
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tll.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tlr.values = true := by
  decide +kernel
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27trl.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27trr.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 423173257
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1ff33c310f30cccf330fcc3fc3cf00fc3c3000c0c3033c3ff0
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333f8ffef008ffdfff4c3e0ff4cfdf3f40fdc0f7c3dc3f73fd
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 423173277
noncomputable def c29tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff003330cc0fc33f000c0c30f0c0ff0
noncomputable def c29tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f130c7c31cf30fccff300f1
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c29tll c29tlr
noncomputable def c29trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0200fb3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c29trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tll.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tlr.values = true := by
  decide +kernel
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trl.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trr.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 423173357
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1268ca04002be4f92c01560000a0400000032812aca0022260002a22d92c00000000600000364d1800000f934600002b64f92c
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16530000403000a0001638002b64d58e000af935638055c9f27b5000116c9a5400049f2695015716c9ed4ab28000302
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22952351381) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24f945b20222f93db27be4d6c9a88b40040000), (unpackWindows 4 3 5 0x15655940028000), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22952351381) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 423173377
noncomputable def c31tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ccfc33003cc0cf300f30000c0f030fc0c0f0cc
noncomputable def c31tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f1033c433f13cfc4f0f13c0c7f031003c7f0f1
noncomputable def c31tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c31tll c31tlr
noncomputable def c31trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33e0c0fbf03e0ccfbf0020c3f4f0fdfc3f40f02
noncomputable def c31trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff0fef000fff3e03cf83f3e3fcf8f0fe
noncomputable def c31tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c31trl c31trr
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c31t⟩
theorem c31tll_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tll.values = true := by
  decide +kernel
theorem c31tlr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tlr.values = true := by
  decide +kernel
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c31tll c31tlr (by decide +kernel) c31tll_closed c31tlr_closed
theorem c31trl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trl.values = true := by
  decide +kernel
theorem c31trr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trr.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c31trl c31trr (by decide +kernel) c31trl_closed c31trr_closed
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 423173437
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c7cfc0ff0ffc0fc3c3c00c0c30f0c0cfc
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffec00fc0230f8cfe33f7cfd0fc7c3d03f7ffd
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 423173457
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffc0fc0cfc00c0c30f0c3cfc
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffec00fc0230f8cfef3f4ffdf0f40fd33f7ffd
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 423173477
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f3c3000c0c300fc03fc
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00333fbcfe3ffbc0230fbcfd03f4cfdfff7c3e
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 423173537
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffc0fc0cfc00c0c30f0c3cfc
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc3e33f8ffef3f7ffdf0f40fd33f7c02
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 423173557
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f3c3000c0c300fc03fc
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffec00fc0230f8cfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 423181217
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0fc7c3d03f7c3100c0c30f0c00f1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfe3ffbc020ff4ffdfff4c3e
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 423189217
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0033cffbf3fe00ffbf0020c0f833fe3c3f400f10c3f7f030000c0f0303c0c7f0fd
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 4263197217
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3e3c00bf0023c3f7303d0c3f7f0fdc03c4f031003c7f030000c0f0300c0c4303d
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cfc0f3fc0cf00f3c33cfc033fc0030033cc0fe0c0f800fef03f8c0cf
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3c3f0cc00), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 5543197217
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0fbf0020c0f8f0fd0c3f730fdfc3f4c0f1003c700f1fc0c00030c00c0f0303c0c7c0f1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff0f3f03cf30f3c33cff033f00cf3033f000ff000c000f0033c03cf
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 9383197217
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc40f1f0c43313cc4f30fcc3c3000c0c300cc0c31
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc08cc2f3f7ffdf00bf3d03f433dffc7c3d3cf4cfd
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3fffb003cc0cf3efcf8c3e3f0bfc2f0fbcfe
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfcf0f00fcc3cccf
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 10663197217
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ff1fcc40f133c4f30fcc3c3000c0c300cc3c31
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc08c02f00830233f7cfdf0f7f3d03f7ffd
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303030fcfefffb0030cf8f3eff08c3ef0fbf3e
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cfcc3f0cf0f0f3c3c03cccf
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 11943197217
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156dc45b54000390328101560445a54055b64eaa12aeb16e236005580002810000000060000049c81802aca00222600000003281
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d6d88b712c002a22d92f000b88b64bd75b222dc4b594c000100c000364e403000a0001638002c9c858e2aeb16cace800045b2717
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497026) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22dc45b26e220445b27622d445b27200040000), (unpackWindows 5 3 5 0x1575015655940028000), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497026) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 15783197217
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ff0cffcf3fff000ff0020c0f803ff3c3f400f10c3f7f030000c0f0303c0c7f0fd
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 17063197217
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0020c0f8f0fdfc0f430fdfc3f7f031003c7f030000c0f0303c0c4f03d
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fffc3fc03ff0cfffc0030c3fcf0fefc0f830fefc3f8f0ff
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 22183197217
noncomputable def c46tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f1fcc40f133c4f30fcc3c3000c0c300cc3c31
noncomputable def c46tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02fc083fd3ff7ffd03f4cfdffc7c3dfcf7cfd
noncomputable def c46tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c46tll c46tlr
noncomputable def c46trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003cc0fcfe3ffbffe3cfbf3eff08c3ef0f8cfe
noncomputable def c46trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffccff0ff0f0f3c3c0fccff
noncomputable def c46tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c46trl c46trr
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c46t⟩
theorem c46tll_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tll.values = true := by
  decide +kernel
theorem c46tlr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tlr.values = true := by
  decide +kernel
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c46tll c46tlr (by decide +kernel) c46tll_closed c46tlr_closed
theorem c46trl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46trl.values = true := by
  decide +kernel
theorem c46trr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46trr.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c46trl c46trr (by decide +kernel) c46trl_closed c46trr_closed
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 23463197217
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c3dfcc40f1f3c4f30fcc3c3000c0c300cc3c31
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c23f0bf02330bcc23ff7ffd03f4cfdf3f7c02
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cffefffb003fcfbcfe30fbc3e3cf83fe
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcf0f03fccfccff
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 24743197217
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00bf3fdffff4f0fdfc0f430fdfc3f4f3f1003c40cf103cc000303c0c3f0303c0c4fff1
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffff0ff03f0cf0ffffff83f3efc3fbf3fef000c03ff
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 8295045237
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4c0c00c30300033c0c
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0330fbc3ec00fc03
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 8295045277
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c002fc00800f100008c0023c033f00c000c0000c0c030f031
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00ffc03ff0030003c300ff000c30030000f00033000cf003
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 8295045297
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300c003c00fc03f00bc3103c4c0c00c000cf030c3e
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 8295045337
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00f003300c00ff00bc3103c4c0c00c000cf030c3e
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 8295045377
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0c40f1000bc0c00c000c3030c31
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303f00330fbc3e000cc03
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 8295045397
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300c003c00fc03f00bc3103c4c0c00c000cf030c3e
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 8295045457
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300cc3ec00fc0303c4c31f0c4c3c00c003cf0f3c02
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 8295045477
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300cc3ec00fc03300bc3103c4c3c00c003cf0f3c02
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 8295045497
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00f003300c00ff00bc3103c4c3c00c003cf0f0c3e
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 8295045597
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1370ca057968110cb9cb72e9ba6d005580002810000000ca04abcda0e9b4cb73683a6d0002a20e9ac000000006000003a6e180000ae9ba6b0abcba6e9b4
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058e000ae9b9639796cdd3cb96e5b374f2e4ab280003025e5b074f2e5b96c1d3cb95e5a0b432e5b9682d0cb90157074f2e4055cdd3cb9
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895826525369) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x41d37170001374dc5f2dcba6e6ce594c000100c05581107172af36839b3b2dcda0e6cecb72005a908abca20e6cecb728839b38abcba6e6ce
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1796cdd37676e5b374dd9d796c1d37676e5b074dd9c055cdd37675e5a0b41d9db9682d07676e680002c8f2dc80168536e680002d6c055c1d3767
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110531099) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495163890242) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xb4dd383a60b400883a6eb41c88380040000), (unpackWindows 8 3 5 0xcb7255e5b96af2d015655940028000), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895826525369) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110531099) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495163890242) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 14695109217
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cdfc00830cd3c3c7f0f13c337f031003c7f030000c0f0303c0c430f1
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03f3c00ff0030c0fcf33efccf8033e3c0fbf03e0ccfbc003
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 14695181217
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfdf0c40f100c0c30f0c03f1
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc03f00c03f33f8ffefff7c0230fb003
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 14695189217
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f8f0fdfc3f7f0023c0c400f1000c0f030fc0c030fd
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03ffc00c303f3c0ffc0030cff8f3fefcff8f003
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 21095045237
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c333f0cc0c330c0ccf033330cc00330c00cf0030000c000c30030c003300cc
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fff03f0c0fcf003fc00f303fcc0fbf0020c0f8c0f1003c700f1f03c7c003
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 21095045277
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1cc0c7f0cc0c0c4f031cc333c0cc0c33300cc000c000cc30330f0cc
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0fc303f3c00ff003cc0ffc03e0c0fb003efc008003e300fbc003
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 21095045377
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aca0000c08002800058e001e8945b440f7a2516d17bde8945b4405580002810000000ca040f6a251a6c00000000600002a251a2c7bda89469b1edd8008bc9
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7b76044a37dbbb8008963ddf0000100c05581128972aca002246c0f68112dc67bda044b7180f7ca347b66eee0003088007ca347b67bdf28d1ed96530000403
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77809558) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x22489440040000), (unpackWindows 11 3 5 0xf6edbbbbdef03de003def681ed015655940028000), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77809558) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 21095045477
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0023c0c7f031003c4f0fc000c000fc0c3f3f0fc
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fc303f3c0fcf0033c0fbf03ef000ff003
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 21095045497
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f0c0fcf03f3c00c303ef000ff003003c7f0fc3c0c430fc000c000fc3c3f3f002
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 743053537
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f103c70f133c70f000f0c3000c303003c3c31
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0ccc3ef0f8cfe03370cd3fc7ff1f037c02
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 21223077217
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c3c3100c0c3003c00f1
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fbcfec0cfc02f0340cdc334c3e
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 743093237
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c3ccf0f03c000f0303c00cf03ccc0c330f0cc3c030000c0c030cc0c3f330
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c4f0f1fc0c7f30c3c0c400f10cc33fc0c00c303c0c3c033f00c3f030f30c
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf334fccdfcc37f00d3cc37c0cdfcfc433f13cfc7fcf10f3c4fcf100fc4f00d
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfef00cc3cfe3c3fbf0fe3f3f8f33efccf8f03efc008303efc0f830fe
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 743093257
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030c30c33f330cccc0f33000c30c330f0cc00330000c33030c0cc03330
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c7f0f1c03c4c0f1f03c4f031fc0c4f30c0cc33330cfcc3000f1
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c70tll c70tlr
noncomputable def c70trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccdf33340ccd30337c0cdc33373cf13f3c7ccf1c33c4ccf10f3c7fcf1
noncomputable def c70trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccfbc0330ccfb333e3ccf8303ecc0fbfccdcf334fccdfc00bf03e
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trl.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trr.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
