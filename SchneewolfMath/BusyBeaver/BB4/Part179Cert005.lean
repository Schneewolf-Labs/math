import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c863M : Machine 4 := unpackMachine4 15667365397
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf130c40f133c4ccc00c30300333ccc
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc0c330fbc3e0c0c03f
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 15667525397
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080f1c3c703100c00ccc330c31
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30cf0330f8303cc0ff03
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 15667685397
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0f10008c3100c00ccc3300f1
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30cf0330f8303cc0ff03
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 15667845397
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fb0f1f008c3100c00ccc3300f1
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30cf03c00c303cc0ff03
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 15668165397
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e0c0c0c330c40f100c0c0c0333c02
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 15668485397
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f8303030c0f100c00cc30c7c02
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 15668645397
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0c0c0c300fc0f1f008c3100c00ccf0c4c3e
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 15669125397
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e0c0c0c3f0c40f100c00cc30c7c32
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 15669285397
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f8303030c0f100c00cc30c7c32
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 15669445397
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c7c3230f8c3100c00ccc3300f1
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30cf03f00c303cc0ff03
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 15669765397
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc30330fbc3e030c0f133c4ccc00c00cc30c7c32
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 16947525397
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03f3c0c303cc0c0c330080f1c3c70cc00c00ccc0c4c3e
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 16947685397
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0cc3e0c0cf03c00b0f1000b0cc00c00cc03c4c02
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 16949125397
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e0c0c0c303c4c3200c00ccf0c7c32
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 1779365397
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf13f30ccc0f30031cfc30f00fc333000c303003c00cc
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c3cffe33fbcfefffbc3e3cf8f023fc4c0230fbf3e
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 3059365397
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf10fc40310f30fcc03c73f0033333000c3030c3c0ccc
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30ff3f8ffefff8f3efcf8c3e3008f02f0f8cfe
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 4339365397
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf13f30ccc0f300310c333f0003333000c3030c3c00cc
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c3fffefcfbcfe000cc3ef0f80c23008f020f08f3e
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 8179365397
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4ccc3f30031c3c33f000c3030ccc00cc
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfefff8303f0f8f3e3008f0230fbf3e
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 9459365397
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4ccc3f30031c3c33f000c3030ccc00cc
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfefff8303f0f8f3e3008f0230fbf3e
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 10739365397
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf13330fcc00c70f0cfc033000c3030ccc00cc
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3ff3ef3fbffe30fbc3e0008c023c08f3e
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 12019365397
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4ccc3f30031c3c33f000c3030ccc00cc
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3fcfefff8003f0f8f3e3008f0230fbf3e
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 15859365397
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4ccc3f30031c3c33f000c3030ccc00cc
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfefff8303f0f8f3e3008f0230fbf3e
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 20979365397
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c4fcc33303cc00c70f0cfc333000c303003c00cc
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cfcffe33fbcfefffbc3e3cf8f023fc4c0230fbf3e
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 22259365397
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4ccc3f30031c3c33f000c3030ccc00cc
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfefff8303f0f8f3e3008f0230fbf3e
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 23539365397
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c4fcc0330ccc00c73f0003333000c3030c3c030c
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c33ff3fbffe000fc3e3cf80c23008f0230fbf3e
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 499533397
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f1333300c31003c4c0cc000c00330003300ccc
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33030ccfb333e00c0c303e333c40c0d0cc0b303e
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 2) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 499541397
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc0340f10cc7331c3c703130c70cc00c00cc00c7c31
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c30330f8f3ecc0cf02fc08c02f03730df008cc2
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 499549397
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc34c0df03400d03c70f1c03433130c7c3100c403003330ccc0c7331
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0cf3e3308c3e0c0ff02cc08f02f008002c008c020c080c2
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 499557397
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0dc034c0dc3c733103c400df0c703130c70cc00c00cc00c4331
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0c0c3cc0f0030c0cf033cf8cc230f8f02300bc02fc08003
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 499573397
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c33030f0f8303ecc0fb3c3e0303400f1303c4c0cc000c000cc030c43302
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 499581397
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d30370f1ccc40f1003703130c70cc00c00cc00c7c31
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff033cf8303cc0ff02330bc02cc34c023c08c3e
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 499589397
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3303400023003400f1303c40c0d330c4c031030c4c0cc000c000cc000c4c331
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303ccc0f3c3ecc0f83c3e00c0f3302cc30b3c02cc0083c020cc08303e
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 499597397
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300203034cc0d0003400f1303c4c00d330c4c031030c4c0cc000c000cc000c4c331
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330300c0c33030c00f3c3e0000f3003cc0fb30c20c0f833020f00b3c02ccc083c3e
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 499621397
noncomputable def c896tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c7c031cc0c7c0cc000c000cc30330c031
noncomputable def c896tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330f7c03d030f400f1cccc4f331fccc4c0f1
noncomputable def c896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c896tll c896tlr
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc0f33033cc0c03030c0fb303e0cc0cf0c23c0083302ff0f43c3dcf0f4fc3dcc00bf0c2
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248893) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c896t⟩
theorem c896tll_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tll.values = true := by
  decide +kernel
theorem c896tlr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tlr.values = true := by
  decide +kernel
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c896tll c896tlr (by decide +kernel) c896tll_closed c896tlr_closed
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248893) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 499629397
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d30f70f1ccc40f100f703130c70cc00c00cc00c7c31
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff033cf8303cc0ff02330bc02ccf4c023c08c3e
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 499637397
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33d30f7c3d00f40f1c3c703df0c703130c70cc00c00cc00c7331
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ccc3cc0fc030c0cf033cf8cc230f8f02300bc02fc08c03
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 499653397
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc40c3d003c4c0f100fc403cc30f3000cc000c000f0303300c31
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf030fc0f30fe00c0c33030f0fb3c3e0fc08303ecc0f830fe
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0x3300), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 2) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 499661397
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c33030f0f8303ecc0fb3c3e030f400f1303c4c0cc000c000cc030c43302
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 499669397
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0f3c3e00c0f303e00308303e0f0f80c3d303c4003d030c4003000330c0cc003c43302
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 499677397
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4c33d030f4ccf1300f4cc3d003c40c3100cc4c0cc000c000cc33330c0f1
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc30f30c00c300c0c33030c30c3c3ecf0f8303e0c3083cc2cc0fb333e
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 2) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 1779685397
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc080ff10ffc400f10ff300c310cfc433cc33fc000cc30fc00030303c003f003fc00fcc
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c030303c0c3ffe3cffb0ffe3fffb03fec03f8f0fec00f8c0c230f08cfc20c0f833fe
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 3059685397
noncomputable def c904tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3003cc0cf30cff0000c0c0f030fc000cc
noncomputable def c904tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc083ff10cc0833f1030c400f100fc40ff1
noncomputable def c904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c904tll c904tlr
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c030303c0c3ffe3cffb0ffe3fffb03fe0c3f8f0fe0c0f8c3c233f0b003ec03f833fe
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c904t⟩
theorem c904tll_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tll.values = true := by
  decide +kernel
theorem c904tlr_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tlr.values = true := by
  decide +kernel
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c904tll c904tlr (by decide +kernel) c904tll_closed c904tlr_closed
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 2) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 2) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 4339685397
noncomputable def c905tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc33fc000cc0cf30c3f0000c0c0f000fc00ff0
noncomputable def c905tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c20cc083f02303080ff1030c400f10cfc43ff1
noncomputable def c905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c905tll c905tlr
noncomputable def c905trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fec03f8f0fe00ff8303e03f08cfc2c00f800fe
noncomputable def c905trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c030303c0c3ffe3cff80ffec3ff8fffe
noncomputable def c905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c905trl c905trr
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c905t⟩
theorem c905tll_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tll.values = true := by
  decide +kernel
theorem c905tlr_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tlr.values = true := by
  decide +kernel
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c905tll c905tlr (by decide +kernel) c905tll_closed c905tlr_closed
theorem c905trl_closed : every (GhostNGram.checkLocal c905M c905S 2) c905trl.values = true := by
  decide +kernel
theorem c905trr_closed : every (GhostNGram.checkLocal c905M c905S 2) c905trr.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c905trl c905trr (by decide +kernel) c905trl_closed c905trr_closed
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 2) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 8179685397
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc083f020cfc40c31003c43ff10cf30cff000330c0f0000c00c3030fc03fcc
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0f0fc3ffb03fe3cff8fffec03fb0c3e0f0fb003e30f08cfc20c0f8f0fe
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 3 3 2 0x3300), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 2) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 9459685397
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33020fc0833f1030c400f10ffc400cc0cf30c3f0000c0c0f033fc03fcc
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f0f3cffb0ffe3fffb00fe3c3fb003e30f08cfc20c0fb03fe
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 2) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 2) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 2) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 10739685397
noncomputable def c908tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cc03f30cff00033003cc00fc0c3f0000c000f0303c00ff0
noncomputable def c908tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf020fc080c0200c0833020cfc40ff1030c400f100fc43ff1
noncomputable def c908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c908tll c908tlr
noncomputable def c908trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fe0c3fb003e0c0f800fe03f08cfc23030803c230f08003e
noncomputable def c908trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0303c3c3ffe3fff803033cff80ffe00ffb03fe0cffb0ffe
noncomputable def c908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c908trl c908trr
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c908t⟩
theorem c908tll_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tll.values = true := by
  decide +kernel
theorem c908tlr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tlr.values = true := by
  decide +kernel
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c908tll c908tlr (by decide +kernel) c908tll_closed c908tlr_closed
theorem c908trl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trl.values = true := by
  decide +kernel
theorem c908trr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trr.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c908trl c908trr (by decide +kernel) c908trl_closed c908trr_closed
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 2) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 15859685397
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0f3f0c0f8c0c2c00f8f0fe0cfc40c31003c400cc000c0c0f00cf303302
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 20979685397
noncomputable def c910tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc33fc000cc00f30ccf0000c0c0f0033c0c3f0
noncomputable def c910tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc20cc083f023030833f1030c400f100fc43ff1
noncomputable def c910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c910tll c910tlr
noncomputable def c910trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cfec03f830fe3c3fb033e33f0b003e0c0fb0f3e
noncomputable def c910trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc030303c0f0ffe3f3fb03fe3cff8fffe
noncomputable def c910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c910trl c910trr
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c910t⟩
theorem c910tll_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tll.values = true := by
  decide +kernel
theorem c910tlr_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tlr.values = true := by
  decide +kernel
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c910tll c910tlr (by decide +kernel) c910tll_closed c910tlr_closed
theorem c910trl_closed : every (GhostNGram.checkLocal c910M c910S 2) c910trl.values = true := by
  decide +kernel
theorem c910trr_closed : every (GhostNGram.checkLocal c910M c910S 2) c910trr.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c910trl c910trr (by decide +kernel) c910trl_closed c910trr_closed
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 2) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 22259685397
noncomputable def c911tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc003300ccc0cf30c3f0000c0c0f0333c0cff0
noncomputable def c911tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333083f02303083ff1003c40cf10cfc43302
noncomputable def c911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c911tll c911tlr
noncomputable def c911trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fb0f3e0fcfb033e33f0b003e0c0f8333e
noncomputable def c911trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcfffe00c0cf3fec33f8fcfec0ffb0ffe
noncomputable def c911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c911trl c911trr
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c911t⟩
theorem c911tll_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tll.values = true := by
  decide +kernel
theorem c911tlr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tlr.values = true := by
  decide +kernel
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c911tll c911tlr (by decide +kernel) c911tll_closed c911tlr_closed
theorem c911trl_closed : every (GhostNGram.checkLocal c911M c911S 2) c911trl.values = true := by
  decide +kernel
theorem c911trr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911trr.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c911trl c911trr (by decide +kernel) c911trl_closed c911trr_closed
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 2) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 23539685397
noncomputable def c912tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3000cc00f3033cc333c0c3f0000c0c0f0033c0cff0
noncomputable def c912tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc20fc08c0c2033083ff1003c403f10cfc43302
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c912tll c912tlr
noncomputable def c912trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fb0f3ec03f830fe00cfb033e33f0b003e0c0f80f3e
noncomputable def c912trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f3fff8030303c0cf3fe0f3f8fcfec0ffb0ffe
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c912t⟩
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tll.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlr.values = true := by
  decide +kernel
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trl.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trr.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 3059845397
noncomputable def c913tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc31cc0c4f031fc0c70031000c000ccc03303031
noncomputable def c913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f331fccc43331f30c4fc31ff0c73331
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199729) c913tll c913tlr
noncomputable def c913trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30bf3023c30833020c008f002fc00b3302
noncomputable def c913trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003cc0c3f030f03033000fc00300c0fc303
noncomputable def c913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c913trl c913trr
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c913t⟩
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tll.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlr.values = true := by
  decide +kernel
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199729) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913trl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trl.values = true := by
  decide +kernel
theorem c913trr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trr.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c913trl c913trr (by decide +kernel) c913trl_closed c913trr_closed
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 4339845397
noncomputable def c914tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0310c0c730313c0c40031000c000ccc03330031
noncomputable def c914tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1cccc4f331fccc7fc31c30c7cc313f0c43331
noncomputable def c914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c914tll c914tlr
noncomputable def c914trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c2ccc0bf3023c30bf002c000830023c0083302
noncomputable def c914trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00ff0c0cc0c3f030c03030000cc003f000f0303
noncomputable def c914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c914trl c914trr
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c914t⟩
theorem c914tll_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tll.values = true := by
  decide +kernel
theorem c914tlr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tlr.values = true := by
  decide +kernel
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c914tll c914tlr (by decide +kernel) c914tll_closed c914tlr_closed
theorem c914trl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trl.values = true := by
  decide +kernel
theorem c914trr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trr.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c914trl c914trr (by decide +kernel) c914trl_closed c914trr_closed
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 2) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 15859845397
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1030c43331cccc4f031000c000cccc0c7f031
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc03033030c303efc00833023c30bc003
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 17139845397
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c40c310ccc73331cc0c4f031000c000cc0c0c7f031
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ffc00300c0cc0c33c308303e3c00bf0020cc08c003
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 2) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 15860645397
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc0233c7f3103c7cf1f0c403130c4ccc00c00ccf330f31
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfcf3efcf8c3efc0bcc2f0f8303
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 500973397
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc730c03330ccfcc3cf000c3c300cc300c
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cf3e300c30330c8f320034ccd3f34c3e
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 500981397
noncomputable def c919tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc31c03300031c00c7f0f0000c0f0303c3c000cc
noncomputable def c919tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000dff0c400f1c03c73c31330c7cc310f0c4fc31
noncomputable def c919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199729) c919tll c919tlr
noncomputable def c919trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032ccf34f3cdfcf3730cd30337c0cd0c33433cd
noncomputable def c919trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c0f030330c0c303ecccc8f332fccc80303
noncomputable def c919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c919trl c919trr
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c919t⟩
theorem c919tll_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tll.values = true := by
  decide +kernel
theorem c919tlr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tlr.values = true := by
  decide +kernel
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199729) c919tll c919tlr (by decide +kernel) c919tll_closed c919tlr_closed
theorem c919trl_closed : every (GhostNGram.checkLocal c919M c919S 2) c919trl.values = true := by
  decide +kernel
theorem c919trr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919trr.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c919trl c919trr (by decide +kernel) c919trl_closed c919trr_closed
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 2) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 500989397
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ccd00c40cc0f300f13fc3cf00fc3f3000c3c3033c3ff0
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83030ffb0fe33fb3fe3cf8c3eccf8f323f34c32c0f80fe
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 501013397
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc430c0333cf000c3c30fcc3ff0
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf3e000cf323334fcd30c8c3e
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 501021397
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc3e3cf8c323334fcd3cc80f10330031f3c0030f0c3f30ffc030d
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 501029397
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c40cc0f3003103c3cf000c3c30fcc3ff0
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3e33f8ffe3cc8c3e3334fcd30c833e
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 501061397
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030ccc8303e0cff4f0fdfc3f7f032003c7f031030c4f0f0000c3f03000333f03d
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 501093397
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc3e3cf8c3233f4ffd3cc803103303ccf3c0030f0c3f30ffc00f1
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 501101397
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43cc00c40f1f3c3ff000c3c30fcc00cc
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf8cfe3ff8f320ff4ffd30c8c3e
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 501109397
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c40cc0f30031f3c03f000c3c30fcc3ff0
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccfe0ff8ffe3cc8c3e33f4ffd30c8f3e
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 1781125397
noncomputable def c928tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc33fc000cc3c330c3f0000c0c0f000fc00ff0
noncomputable def c928tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff13c3c433f13cfc40c3103f303fcc3ff3000f1
noncomputable def c928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c928tll c928tlr
noncomputable def c928trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fe3c3fbf0fe0cff8303e3ffc433320fccbf03e
noncomputable def c928trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c330f03c3c03030fff8fffeffff80f03
noncomputable def c928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c928trl c928trr
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c928t⟩
theorem c928tll_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tll.values = true := by
  decide +kernel
theorem c928tlr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tlr.values = true := by
  decide +kernel
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c928tll c928tlr (by decide +kernel) c928tll_closed c928tlr_closed
theorem c928trl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trl.values = true := by
  decide +kernel
theorem c928trr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trr.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c928trl c928trr (by decide +kernel) c928trl_closed c928trr_closed
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 2) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 8181125397
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaeb16398b2abab98e62c016716398b26bac58e62c00011639850059b98e62c0000000060000000096140000e6398526bab98e62c
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16716396c4059b98e5b19aeae6396c6abab98e5b100009618a0400039862819aea00458b2aba801162c0000000ca0405980095b1
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24025044524) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cd608b2ae8b3580008a62cd6c732ae9755b1ccaba000a0001238002812c99aaaeb16396c66ba80115b1aaea00456c4002b1cc99a
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1755822c7572cd6c731d5d755b1cc7572cd608b1d5c002b1cc74f5d560002318000012c3030000c730c0c002822c74f
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603501476538) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661476263345) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x231639cc7022c639804b00048000), (unpackWindows 7 3 5 0x155d66ba80b35d5659ac0028000), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24025044524) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 2) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603501476538) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 2) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661476263345) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 10741125397
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc43332003c4f0f100fc403cc3cf3000cc000c000f03c3300c31
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3ff0fe00c0c0f030f0fbfc3e0c0fbf03e030f830fe
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 12021125397
noncomputable def c931tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcdf2004d6c405acd90bb900010718a0405a80095b1adf2004d6c737c801362c0000000ca0405a801362c000000006000000009614adf2004d8b00002586281
noncomputable def c931tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5b826ccc2be6e09b3308002b20ea9a000ae83aa68b5580009a6cdf30742ee4002800048ecdf33642ee405ac1d0bb9adf30742ee4002812ca9a
noncomputable def c931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2988439047097) c931tll c931tlr
noncomputable def c931trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac83a15c002ba0e85700013641c5c00041d0717000a09b215c000012c3030000c838c0ef9bba0ecc2be6ec83b308b5bba0ecc2be5600027380003a0e303
noncomputable def c931trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5bba0e867be6ee83a19ef9b826c8672d6ec83a19ef9bb20e867adf30741d7f37cc1d075fadf33641d7f37ccd9075f016b0741d7cb5b826c867
noncomputable def c931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24374740831) c931trl c931trr
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780528577730) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1383a13641d07320e04d804b00048000), (unpackWindows 7 3 5 0x19be6b7cdf372d6e02d40028000), c931t⟩
theorem c931tll_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tll.values = true := by
  decide +kernel
theorem c931tlr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tlr.values = true := by
  decide +kernel
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2988439047097) c931tll c931tlr (by decide +kernel) c931tll_closed c931tlr_closed
theorem c931trl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931trl.values = true := by
  decide +kernel
theorem c931trr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931trr.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24374740831) c931trl c931trr (by decide +kernel) c931trl_closed c931trr_closed
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780528577730) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 15861125397
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030ccfc33320c0fbf03e030c400f1000c000cc3c330f0f1
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 2) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 20981125397
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333ffccf803030c0f8fcf10cccbf03e003c4fccc030c4f0cc000c000cc03330f0f1
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 2) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 23541125397
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc80ff13ffc4fcf1003c4f0f13cfc4ffcc3cf300fcc3c330003000fc000cc3f3300c31
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f03c0c333fffffbf3fe0fff80303ff3fbf0fe033fbf33e0c0fbf03effcf833fe
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 1781285397
noncomputable def c935tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3300cc33303f000c00f0c3c33f0
noncomputable def c935tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ff1ffc40f13f33fcc00c43f1
noncomputable def c935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c935tll c935tlr
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3fffef3f8ffe0c0ff3ef0f8f3effc8f32fccbcf230f8cfe
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c935t⟩
theorem c935tll_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tll.values = true := by
  decide +kernel
theorem c935tlr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tlr.values = true := by
  decide +kernel
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c935tll c935tlr (by decide +kernel) c935tll_closed c935tlr_closed
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 5621285397
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8f32fcc40f130c80310cc4ccc00c00ccf330f31
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f030f0c30c3cf3efcf8c3e33cbcf2f0f8303
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 8181285397
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8c3200c40f1f0c80cc3330c0c00c000cf033ccc
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3c0030c0cf3e30fbc3efcf800f
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 10741285397
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3230cbc320fc403103c40323f33ccc0f300cc00c00f03333fcc
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ffffbcfe3ff8303fcfbc3e3cf803ef3cbff230f8cfe
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 12021285397
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8c32f0c8f32f33003100c00cc33300f1
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f000c303f0f8f3efcf800f
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 15861285397
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cf1f3c4c32f33003100c00cc33300f1
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3030cfcf3ff0f8f3efccbcf230fbf3e
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 17141285397
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f32f33003100c00cc33300f1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0c0c33f3cfcf3ef3c8c3ef0fbf3e
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 20981285397
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8f320fc403103c4c323f33ccc0f300cc00c00f03333fcc
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0c0cffefff833f33f8f3efcf8c3ef3cbff2f0fbcfe
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 23541285397
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32f0c8f320fc403103c4c323f33ccc0f300cc00c03f03333fcc
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ffffbcfe3ff830303f8f3efcf8c3ef3cbff2f0f8cfe
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 24821285397
noncomputable def c944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7fcc00c7ccc00c00cc3330fcc
noncomputable def c944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbf3230cbc323cc8cf2
noncomputable def c944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c944tll c944tlr
noncomputable def c944trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c303030fcfef0f8f3efcfbffe
noncomputable def c944trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c944trl c944trr
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c944t⟩
theorem c944tll_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tll.values = true := by
  decide +kernel
theorem c944tlr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tlr.values = true := by
  decide +kernel
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c944tll c944tlr (by decide +kernel) c944tll_closed c944tlr_closed
theorem c944trl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944trl.values = true := by
  decide +kernel
theorem c944trr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944trr.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c944trl c944trr (by decide +kernel) c944trl_closed c944trr_closed
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 501493397
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30c303fc0c00330f8f3ef00cc323034f0d00c403000300cc03c4f32
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 501501397
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc30c0ff033cf8f3230fbc033c3400d303403100c00cc03c4c32
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 501509397
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83f13034f0d0f3003100c00f003300f1
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c303fc0fcc333f8ffe00f8c3e3cfbc03
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 501557397
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3f00cc3e3cf830330c8c3d3cf403100c00cc03c4f32
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 501573397
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3f00cc3e3cf830330c8c3d3cf403100c00cc03c4f32
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 501581397
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8c3d3cf40fd00c40f100c00cc0f303f1
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30c0ff03f30cffe30f8f3e33fbc03
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 501589397
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83f130f4f3d0f3003100c03f003300f1
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c303fc0fcc333f8ffe30f8f3e03fbc03
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 563533397
noncomputable def c952tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c300f00c3c330f0c0cc30f30000c30030c30c000f0
noncomputable def c952tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc333300cc303300cccc0c330f0cc3fc3000cc303000cc
noncomputable def c952tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197616) c952tlll c952tllr
noncomputable def c952tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4cc3100cc4c331c3f30cfcc00f3303cc30f30c031
noncomputable def c952tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c34c00d33034c30d00fc4c3f1003c4c0f1333c4cff1
noncomputable def c952tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c952tlrl c952tlrr
noncomputable def c952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c952tll c952tlr
noncomputable def c952trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc080c020f00b3c0233f3430023333403cd30f373002
noncomputable def c952trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f83fc2cff08303ecf30833c20c30b30c20f30b33c2
noncomputable def c952trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c952trll c952trlr
noncomputable def c952trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccffb30fe0f3fb3cfecccfb3f3e330f83c3ecf0f830fe
noncomputable def c952trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0c0f0333c0c3f0330c0c33033000ccc0300c0f3303
noncomputable def c952trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212990) c952trrl c952trrr
noncomputable def c952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c952trl c952trr
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c952t⟩
theorem c952tlll_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tlll.values = true := by
  decide +kernel
theorem c952tllr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tllr.values = true := by
  decide +kernel
theorem c952tll_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197616) c952tlll c952tllr (by decide +kernel) c952tlll_closed c952tllr_closed
theorem c952tlrl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tlrl.values = true := by
  decide +kernel
theorem c952tlrr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tlrr.values = true := by
  decide +kernel
theorem c952tlr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c952tlrl c952tlrr (by decide +kernel) c952tlrl_closed c952tlrr_closed
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c952tll c952tlr (by decide +kernel) c952tll_closed c952tlr_closed
theorem c952trll_closed : every (GhostNGram.checkLocal c952M c952S 2) c952trll.values = true := by
  decide +kernel
theorem c952trlr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952trlr.values = true := by
  decide +kernel
theorem c952trl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c952trll c952trlr (by decide +kernel) c952trll_closed c952trlr_closed
theorem c952trrl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952trrl.values = true := by
  decide +kernel
theorem c952trrr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952trrr.values = true := by
  decide +kernel
theorem c952trr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212990) c952trrl c952trrr (by decide +kernel) c952trrl_closed c952trrr_closed
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c952trl c952trr (by decide +kernel) c952trl_closed c952trr_closed
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 2) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 563541397
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30034300230cc400f1c03c4c03100cc700cc000c000ccc00c70331
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030330c0f30c20c0f803030f00b3c020300b0c023300830c2
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 563549397
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30037000230cc400f1c03c4c03100cc700cc000c000cc000c70331
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0cc303cc308303e00c0c3c02cf00b0c02cc0080c023300830c2
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 563557397
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0020c00b00f130cc400f130034c03100cc700cc000c000ccc00c70331
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0cc3030c0fb000300c0f3c020c308cc020300b0c020f00b30c2
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 2) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 563573397
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300340331003c40cf100cc000cc000c030300f0c00ccc
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030c0f83c3e0ccf830c230c3400cd030083cc2
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 563581397
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030c308303e3c008c00dcc0080c0200cc43031cc0c4c031000c000ccf00c400f1
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 563589397
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f80303cc0080c020c30800f130034c031000c000cc00cc43002
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 563597397
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0d3033400f100fc4c00d00f300331000c000f0003300f31
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330303c0c30fe0c00c03030c0f80c3e0c30833c2000f83c3e
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 2 3 2 0xc0), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179
