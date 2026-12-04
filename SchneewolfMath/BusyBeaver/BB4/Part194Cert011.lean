import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c952M : Machine 4 := unpackMachine4 15397159377
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30c40f100c0c3030330f1
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03fb0fe00fc03ecfc8ff2ffcb03e
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 15397159397
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc3f803fffcb3f23fc80fef3370f13334c3100c0c0c03c43f2
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 15397159437
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f03fb0fe3fc83f2cfcbff233340f1c3c4c3c00c3c3030c7ccd
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 15397159457
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c0c3cf0f3c31
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccfef3f80fecfc8ff2ffcb0fe
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 15397159477
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c0c3cf0f3c31
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 15397159537
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc03ff03f3403f2303fb3031003c7303c000c033f0303f030cd
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 15397159557
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3340f100c0c3c30c70f1
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fe00ffff20fcb3f23fc80fe
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 15397159577
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb03fffcb3f23fc80fef3370f13334c3100c0c3c03c43f2
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 15464359217
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc3fb003ffcb3f23fc80fef334c0d33340f100c0c31c3c43f2
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 16104359217
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30340cdc3340f100c0c3030c70f1
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc3fb03300ffff20fcb3f23fc80fe
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 15403559217
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23337ccdf0c80f100c0c31f0c70f1
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc3f8cfef3fbc3e3fcbff230f80fe
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 15406759217
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f23337ccd0fc80f100c0c31f0c70f1
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30fccfeffc80fec3fbcfe
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 15413159217
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc03f2303f8c03f003c430cd000c033f0cc0c40fcd
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 15480359217
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdcf34fcdf334c0d33343cd3fc43f1cfc40f100c0c31c3c7ff1
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ffffec00c0ffcffb0fe0ffbff2cfc8ff203f8ffe
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 16120359217
noncomputable def c966tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c0c3030c70f1
noncomputable def c966tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34ccd30340cdc337ccd
noncomputable def c966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c966tll c966tlr
noncomputable def c966trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffb0fe0ffbff20fcb3f23fc80fe
noncomputable def c966trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03ffffb03300fc0ff
noncomputable def c966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c966trl c966trr
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c966t⟩
theorem c966tll_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tll.values = true := by
  decide +kernel
theorem c966tlr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tlr.values = true := by
  decide +kernel
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c966tll c966tlr (by decide +kernel) c966tll_closed c966tlr_closed
theorem c966trl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966trl.values = true := by
  decide +kernel
theorem c966trr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966trr.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c966trl c966trr (by decide +kernel) c966trl_closed c966trr_closed
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 15419559217
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec0ffff2cfc8ff203f8ccdf3340f100c0c31c3c43f2
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 16645159237
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bcce3fc83f2cfcbff2f3370f13337c3100c300c03c4c32
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 16645159277
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f13337ccd30c7c3100c000cc0300f1
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc338ccef33bff20fcb3f23fc80ce
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 16645159337
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cdc033c3100c0c30f0c00f1
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00fcff230c83f2cfcbff2
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 16645159377
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef338ff20fcb3f2ffc8c323337ccd03c4030c033c31c3c7c32
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 16645159437
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c40cdc337c3100c0c30c0f00f1
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00fcff230c83f2cfcbff2
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 16645159457
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c003cc0f3c31
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc338ccef33bff20fcb3f23fc80ce
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 16645159477
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bcce3fc83f2cfcbff2f3370f13337c3100c303c03c4c32
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 16645159537
noncomputable def c975tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0ff0ffc303cf3c03f000c303033c33f0
noncomputable def c975tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c4cf1cff3c3103c7cf1
noncomputable def c975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c975tll c975tlr
noncomputable def c975trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff230383f2cfc8ff23f37fcdf3343cdcf34c32
noncomputable def c975trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f3bfcef3383cecf3b03f
noncomputable def c975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c975trl c975trr
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c975t⟩
theorem c975tll_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tll.values = true := by
  decide +kernel
theorem c975tlr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tlr.values = true := by
  decide +kernel
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c975tll c975tlr (by decide +kernel) c975tll_closed c975tlr_closed
theorem c975trl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975trl.values = true := by
  decide +kernel
theorem c975trr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975trr.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c975trl c975trr (by decide +kernel) c975trl_closed c975trr_closed
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 16645159557
noncomputable def c976tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c43fccff00fc00c3030c0f30fc
noncomputable def c976tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334ff1ffc43f1c3c4cf1f3c73f1
noncomputable def c976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c976tll c976tlr
noncomputable def c976trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038ff2ffc83f23f37fcd30cb3f2
noncomputable def c976trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfcef3383cecf3bfce
noncomputable def c976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c976trl c976trr
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c976t⟩
theorem c976tll_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tll.values = true := by
  decide +kernel
theorem c976tlr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tlr.values = true := by
  decide +kernel
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c976tll c976tlr (by decide +kernel) c976tll_closed c976tlr_closed
theorem c976trl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976trl.values = true := by
  decide +kernel
theorem c976trr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976trr.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c976trl c976trr (by decide +kernel) c976trl_closed c976trr_closed
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 16712359217
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcce000fff2cfc8ff23338c323337ccdc3c4030f0c40f1c0343f2
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 17352359217
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd03c70f100c0c30f0c700d
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33803300ffff20fcb3f23fc8cce
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 16651559217
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbccd00c8c3203c70f100c0c31f0c4ccd
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc338ccef33b00e3fcbff200380ce
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 16654759217
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b03fffcb3f23fc8cce30c8ccdf3340f100c3c31c3c43f2
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 16661159237
noncomputable def c981tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c4030c30c33c30cc03c0c00c000c30030003c3c00c
noncomputable def c981tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0c334f0cdfc334c3f1303c7c0f100fc7c3f1
noncomputable def c981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c981tll c981tlr
noncomputable def c981trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff23cfcbf3f203fc833f2fcf37303200fcb33f2
noncomputable def c981trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff300ffc03f303fc30ce3ffcbfff2cc03b30ce
noncomputable def c981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c981trl c981trr
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c981t⟩
theorem c981tll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tll.values = true := by
  decide +kernel
theorem c981tlr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlr.values = true := by
  decide +kernel
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c981tll c981tlr (by decide +kernel) c981tll_closed c981tlr_closed
theorem c981trl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trl.values = true := by
  decide +kernel
theorem c981trr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trr.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c981trl c981trr (by decide +kernel) c981trl_closed c981trr_closed
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 16661159257
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0c40f1c3c4f0c00c030ccc33f0c
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338ff230c83f2cfcbff2
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 16661159337
noncomputable def c983tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x189380002810000000ca0400396567b0000f5959ec000056567c000205acac9007656b2b240000000060007600b2b2401d85acac9000856b2b24
noncomputable def c983tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62575ad6b2609580b5ac962565ad6b2609596b5ac962560016b260958005ac9000e000d854003cacf61500012b3e07589580b5ac9
noncomputable def c983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78443137) c983tll c983tlr
noncomputable def c983trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4135ad64b8ec496b592e04125ad64b8ec4d6b592e3b120016478ec480b592e3b120000e08000006538200016794e0810480b592e
noncomputable def c983trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2159592fc07616564bf002059592fc07656564bf3b135ac9768104d6b25da041202c9768ec496b25da04125ac9768076000048f
noncomputable def c983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014820971994) c983trl c983trr
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2239245277897) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xacac595ab5a96b5016b5ac8b5900b2959e00140018000), (unpackWindows 6 3 5 0x800ec041276240038000), c983t⟩
theorem c983tll_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tll.values = true := by
  decide +kernel
theorem c983tlr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tlr.values = true := by
  decide +kernel
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78443137) c983tll c983tlr (by decide +kernel) c983tll_closed c983tlr_closed
theorem c983trl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trl.values = true := by
  decide +kernel
theorem c983trr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trr.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014820971994) c983trl c983trr (by decide +kernel) c983trl_closed c983trr_closed
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 2) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2239245277897) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 16661159437
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33340cdc3340f1fcf3c31c3c733cc0f033cf3c003030c0cf000f0f3c
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03ffcce3038cce00fcff20fcb3f2ff343cdcf34fcd30cbff2
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 16661159457
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x92720015974124dd519653b360016f440038003615000175464772cd8005bd163ce0000a0539600b4dbc624e0000a0400396ea8b00000000060007600b4da492725baa2c00000003281
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x916ea4c792645ba931c076000048f01d802dd5b939600b756e4e580001e5f2c78005a1e049202df2a800000653823b120000e0b2c780003823b12001687932480b7caa
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1315565803877) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xb72dd400140018000), (unpackWindows 11 3 5 0x124e64990012cb1e9cb00762649049276240038000), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 2) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1315565803877) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 16661159537
noncomputable def c986tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xea555ec0008164aaa401d802caa90076494aaa400000000600076294aaa40020a52aa90008494aaa4
noncomputable def c986tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaabe0740038003615000eaabd85400000032810000a555f0000049557c0624e0000a040002aaf281
noncomputable def c986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 962942896) c986tll c986tlr
noncomputable def c986trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4132529558104a94a5563b132529558ec4800591e3b120000e08000006538200015794e08ec4a94a556
noncomputable def c986trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2059552fc07649554bf002125552fc07629554bf0412592955810480b255601d8000123c00829554bf
noncomputable def c986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014843614550) c986trl c986trr
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78313501) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x59564aaa9550164aabcb25494a529400140018000), (unpackWindows 5 3 5 0x1001d876240038000), c986t⟩
theorem c986tll_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tll.values = true := by
  decide +kernel
theorem c986tlr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tlr.values = true := by
  decide +kernel
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 962942896) c986tll c986tlr (by decide +kernel) c986tll_closed c986tlr_closed
theorem c986trl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trl.values = true := by
  decide +kernel
theorem c986trr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trr.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014843614550) c986trl c986trr (by decide +kernel) c986trl_closed c986trr_closed
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78313501) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 16667559217
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3a920000e080000065382000ee8c62e4003c6318b901da02ba324003ba2e8b9000e57462e40000003281000000006014938000281000e000d454003c5d18b9
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x395d173601d4000123c000463171e01d402ba49800395d26aa0000e8b9c7800045d171e0000e8b8e08000462e3823a920015c780003a3171e
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73196418) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x463174631744ae8ba2e015c00140018000), (unpackWindows 4 3 5 0x1d475240038000), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73196418) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 16734759217
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fcbccd30c8cf2c3c7c0d00c3c3103c4ccd
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3ff33b0033fcbff2333b03f
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 17054759217
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3233c8ccd03370cdf3340f1c3c7c3000c0c30f0c7c0d
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f00ff03fccfcccef338ff20fcb3f2ffcb003
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 17374759217
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbccdc334ccd30cb0f1f037c3100c0c3003c40cd
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fc0fc33fccffccec0cfff2cfc8ff2333803f
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 17694759217
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c8c3233c8fcd0f373cdff34ccdc3c7c0df0c403033c3cf003c7ccd
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fffcfc0ffccff03f0cfcf3fc0ccccef33bff2cfc8ff2303803f
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 16677159237
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ccd03c70f133c4cccf33300c00c3030f033c31
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb03f0ffb3fe3ffbff233fb3f230c83f23fcbcfe
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 16677159277
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f13337ccd30c7c3100c0c0cf0300f1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 16677159337
noncomputable def c994tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c3cc30fc0c00c30c30c03030cc0c0c030000c30030f00c0f030
noncomputable def c994tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00cfc033c00c0c033300c00033000ccf0c0fc30ff0c0c00c
noncomputable def c994tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15408) c994tlll c994tllr
noncomputable def c994tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30cf0c33fc0c00c33030c0f0333c0cc3030cc0cf3030fc0c
noncomputable def c994tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331003c7f0cc3c0c4fc310c33330ccccc30f30cfcc30f0cc
noncomputable def c994tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c994tlrl c994tlrr
noncomputable def c994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c994tll c994tlr
noncomputable def c994trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cdc0334c0cdf0334f0f1fc3c430f1303c7c0f1cc3c400cd
noncomputable def c994trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcb333200fcb03f20f0cb3c32fc3343032cc0c83332
noncomputable def c994trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c994trll c994trlr
noncomputable def c994trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fef0ffb3cfe00ffb03fe0c3fb30feccfc8f3f2fcfc83cfe
noncomputable def c994trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3ff30ffc03f030ff0c3f000ff003fccff8f3fefcff8c03f
noncomputable def c994trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c994trrl c994trrr
noncomputable def c994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c994trl c994trr
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c994t⟩
theorem c994tlll_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tlll.values = true := by
  decide +kernel
theorem c994tllr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tllr.values = true := by
  decide +kernel
theorem c994tll_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15408) c994tlll c994tllr (by decide +kernel) c994tlll_closed c994tllr_closed
theorem c994tlrl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tlrl.values = true := by
  decide +kernel
theorem c994tlrr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tlrr.values = true := by
  decide +kernel
theorem c994tlr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c994tlrl c994tlrr (by decide +kernel) c994tlrl_closed c994tlrr_closed
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c994tll c994tlr (by decide +kernel) c994tll_closed c994tlr_closed
theorem c994trll_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trll.values = true := by
  decide +kernel
theorem c994trlr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trlr.values = true := by
  decide +kernel
theorem c994trl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c994trll c994trlr (by decide +kernel) c994trll_closed c994trlr_closed
theorem c994trrl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trrl.values = true := by
  decide +kernel
theorem c994trrr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trrr.values = true := by
  decide +kernel
theorem c994trr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c994trrl c994trrr (by decide +kernel) c994trrl_closed c994trrr_closed
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c994trl c994trr (by decide +kernel) c994trl_closed c994trr_closed
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 2) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 16677159377
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337c3100c3c30f0300f1
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccfef3f8c3ecfc8ff2ffcbc3e
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 16677159397
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80f100c3c0cf0c70f1
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30fccfecfc8ff2ffcbcfe
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 16677159437
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccfef3f8ff20fcb3f2ffcbccdc3c4ccdf0c4030f0c3c3c03c4c32
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 16677159457
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f33fbcfe3fc83f2cfcbff2f3370f13337c3100c3c3c03c4c32
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 16677159477
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccfef3f8ff20fcb3f2ffc8c323337ccd03c4030f0f3c31c3c7c32
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 16677159537
noncomputable def c1000tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3c33f3cfccfc0ff000c3c300fc3ff0
noncomputable def c1000tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33373f13fc7ff103c70f13ff3ffcf0c43f1
noncomputable def c1000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1000tll c1000tlr
noncomputable def c1000trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb3f23fcbff2ff34c320f373cd3f343f2
noncomputable def c1000trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3ffbffef3f83fecffb03f
noncomputable def c1000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1000trl c1000trr
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1000t⟩
theorem c1000tll_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tll.values = true := by
  decide +kernel
theorem c1000tlr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tlr.values = true := by
  decide +kernel
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1000tll c1000tlr (by decide +kernel) c1000tll_closed c1000tlr_closed
theorem c1000trl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000trl.values = true := by
  decide +kernel
theorem c1000trr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000trr.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1000trl c1000trr (by decide +kernel) c1000trl_closed c1000trr_closed
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 16677159557
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f33fbcfe3fc83f2cfcbff2f3370f13337c3100c3c3c03c4c32
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 16677159577
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f33fbcfe3fc83f2cfcbff2f3370f13337c3100c3c3c03c4c32
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 16677159597
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337c3100c3c30f0f00f1
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3fb03f33ffc3ecfc8ff2ffc8cfe
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 16744359217
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcfec00fff2cfc8ff233f8c323337ccdc3c4030f0c40f1f0343f2
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 17384359217
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd03c70f100c0c30f0c7c0d
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff3fb03300ffff20fcb3f23fc8cfe
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 16683559217
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccfef3fbff2cfc8ff2f0fbc32f334c32c3c4030f0c40f133343f2
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 16686759217
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfec0ffff2cfc8ff233fbc32f334c32c3c4030f0c40f133343f2
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 16693159237
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4fccff33c31c3303cc00c000c03333cc
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffff233fbcfe0fcb3f23337ccd30c8ff2
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 16693159257
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd3f33fcc00c03cccf33c31
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccfef3f803fcfc8ff2f334c320fcbff2
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 16693159277
noncomputable def c1010tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf33ff003330cc0fc33f000c00f0c3c0ff0
noncomputable def c1010tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f34ff1ffc4ccdc3c43f1ff33c3103c73f1
noncomputable def c1010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1010tll c1010tlr
noncomputable def c1010trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3fbff200f8c3e0fcb3f23f37fcd30c8ff2
noncomputable def c1010trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3ffbffef3f83fecffb03f
noncomputable def c1010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1010trl c1010trr
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1010t⟩
theorem c1010tll_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tll.values = true := by
  decide +kernel
theorem c1010tlr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tlr.values = true := by
  decide +kernel
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1010tll c1010tlr (by decide +kernel) c1010tll_closed c1010tlr_closed
theorem c1010trl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010trl.values = true := by
  decide +kernel
theorem c1010trr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010trr.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1010trl c1010trr (by decide +kernel) c1010trl_closed c1010trr_closed
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 16693159297
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf0c40f1c3c73cc3f330cc00c00cc0f33fcc
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffcfe00ff03fffc8c3e0fcb3f23fc8cfe
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 16693159337
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4935c464b5324d71192d0000000ca04003800361500015c4647649596b88d8624e0000a0400396b88b00000000060007600b5c244aec02d70f2cf38000281
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x916b84c792645ae131d32480b55e201d8000123d2bb00007973b120016a797678005a9e3b120000e09767800038200000194e0812480b55e2
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2514032286549) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x16b8016a00140018000), (unpackWindows 11 3 5 0x95da49900125d9e03b2495a649049276240038000), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2514032286549) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 16693159357
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe57c9aa400035e3281000e000d454003b5e351501d526c649149380002810000000060000049af18001d402be4900000003281
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d526bd23cea4be4d8be3a9319362f8075000048f3a920015e780003e4d79e3a920000e0800000653820000f194e08000464d79e
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996353705) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8c8af949b1935e02be326be4d000ad78c0018000), (unpackWindows 4 3 5 0x1d475240038000), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996353705) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 16693159377
noncomputable def c1014tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf103f30cfcc3c0c403cc000c00ff030330c3cc
noncomputable def c1014tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330320c33433cd0ff343ff10cfc4f3f103fc4fff1
noncomputable def c1014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1014tll c1014tlr
noncomputable def c1014trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fe03fcb303e0c3fb3f32cccc80f320fcc803f2
noncomputable def c1014trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff30fff3ffeccff80ffe0fff8c03f
noncomputable def c1014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1014trl c1014trr
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1014t⟩
theorem c1014tll_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tll.values = true := by
  decide +kernel
theorem c1014tlr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tlr.values = true := by
  decide +kernel
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1014tll c1014tlr (by decide +kernel) c1014tll_closed c1014tlr_closed
theorem c1014trl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trl.values = true := by
  decide +kernel
theorem c1014trr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trr.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1014trl c1014trr (by decide +kernel) c1014trl_closed c1014trr_closed
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 16693159437
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c73fc3ff3ffc33f3cfc00c3c30f0f03fc
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffff233fbcfe0fcb3f23337ccd30c8ff2
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 16693159457
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0c40f1c3c4ffc00c03fccff3ffc
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccfef3f8ff230c83f2cfcbff2
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 16693159477
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0c40f1c3c4ffc00c03fccff3ffc
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccfef3f8ff230c83f2cfcbff2
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 16693159497
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf0c40f1c3c73fc3ff3cfc00c0cfc0ff3ffc
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3fb03ff0ffff2f0fb3f2f0c83f23fc8cfe
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 16693159537
noncomputable def c1019tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff30fc0ff33fc3fc3ff000c03f0cfc00fc
noncomputable def c1019tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3fc7ff133343f1f0c40f1c3c73f1
noncomputable def c1019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1019tll c1019tlr
noncomputable def c1019trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8ff2ffc8c3e30c83f2cf34fcdff373f2
noncomputable def c1019trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fffffe0ffb3fe3ffb03f
noncomputable def c1019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1019trl c1019trr
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1019t⟩
theorem c1019tll_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tll.values = true := by
  decide +kernel
theorem c1019tlr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tlr.values = true := by
  decide +kernel
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1019tll c1019tlr (by decide +kernel) c1019tll_closed c1019tlr_closed
theorem c1019trl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019trl.values = true := by
  decide +kernel
theorem c1019trr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019trr.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1019trl c1019trr (by decide +kernel) c1019trl_closed c1019trr_closed
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 16693159557
noncomputable def c1020tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff30fc0ff33fc3fc3ff000c03f0cfc00fc
noncomputable def c1020tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3fc7ff133343f1f0c40f1c3c73f1
noncomputable def c1020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1020tll c1020tlr
noncomputable def c1020trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8ff2ffc8c3e30c83f2cf34fcdff373f2
noncomputable def c1020trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fffffe0ffb3fe3ffb03f
noncomputable def c1020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1020trl c1020trr
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1020t⟩
theorem c1020tll_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tll.values = true := by
  decide +kernel
theorem c1020tlr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tlr.values = true := by
  decide +kernel
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1020tll c1020tlr (by decide +kernel) c1020tll_closed c1020tlr_closed
theorem c1020trl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020trl.values = true := by
  decide +kernel
theorem c1020trr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020trr.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1020trl c1020trr (by decide +kernel) c1020trl_closed c1020trr_closed
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 16693159577
noncomputable def c1021tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff30fc0ff33fc3fc3ff000c03f0cfc00fc
noncomputable def c1021tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3fc7ff133343f1f0c40f1c3c73f1
noncomputable def c1021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1021tll c1021tlr
noncomputable def c1021trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8ff2ffc8c3e30c83f2cf34fcdff373f2
noncomputable def c1021trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fffffe0ffb3fe3ffb03f
noncomputable def c1021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1021trl c1021trr
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1021t⟩
theorem c1021tll_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tll.values = true := by
  decide +kernel
theorem c1021tlr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tlr.values = true := by
  decide +kernel
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1021tll c1021tlr (by decide +kernel) c1021tll_closed c1021tlr_closed
theorem c1021trl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021trl.values = true := by
  decide +kernel
theorem c1021trr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021trr.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1021trl c1021trr (by decide +kernel) c1021trl_closed c1021trr_closed
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 16696359217
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdf3343cdcf340cdc3340f100c3c31c3c4ccd
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffcfe00ff03fffc8c3e0fcb3f23fc8cfe
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 16699559217
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2ff34c320fc8ccdf3340f100c3c31c3c4fcd
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3ffbffec0ffcfe0ffb0fe30f80fe33fb3fe
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 16702759217
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2f334c320fcb0f100c3c3103c4ccd
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff03fffc8cfef3f83ff
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 17992359217
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc3c4cf100c303003c7cf1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fffce300c03f0f3b3cecfc8ff2ffc8fce
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 17995559217
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320fcbcf13337ccd03c70f100c303030c4cf1
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03c0ff3ce3f3bfce033b0ce3fcbff200383ce
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 17998759217
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8ccdf3343f2c3c4cf100c303003c7cf1
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0ffff38c030f3b3ce3f3bc03
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 18011559217
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7780759d900000194e08003ce139c1000f09ce704003ce739c1000e000d854ec58003aa1000000006018b400001800000000ca04003d6709c1
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xec5800040301d8000163c0760075b2e000e3ad9ec80038eb383e0001384e078000427381e000109c0e080004e70382000159c20780004e7381e
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81855362) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xea3ace739c2739c2759c00018000), (unpackWindows 4 3 5 0x1d8762c0038000), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81855362) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 18024359217
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3c4ccdf3370f100c303003c4cf1
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffffe300f3fe3fcbff20ff8ffe
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 18027559217
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcbcf13337ccd03c70f100c3030f0c4cf1
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03c0ff3fe3ffbffe33fbcfe3fcbff2f0f83fe
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 18030759217
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8ccdf3343f2c3c4cf100c303003c7cf1
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff03ff0fccfffff8c030ffb3fe3ffbc03
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 18040359217
noncomputable def c1032tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70f100c303003c4cf1
noncomputable def c1032tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbfcd0fcb3cd3337ccd0f34fcd
noncomputable def c1032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1032tll c1032tlr
noncomputable def c1032trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300fc03c0fcffeffc83fecffbffe
noncomputable def c1032trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c1032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1032trl c1032trr
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1032t⟩
theorem c1032tll_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tll.values = true := by
  decide +kernel
theorem c1032tlr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tlr.values = true := by
  decide +kernel
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1032tll c1032tlr (by decide +kernel) c1032tll_closed c1032tlr_closed
theorem c1032trl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032trl.values = true := by
  decide +kernel
theorem c1032trr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032trr.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1032trl c1032trr (by decide +kernel) c1032trl_closed c1032trr_closed
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 18043559217
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fc8fcdff373f23334cf1f3c40f100c3030c3c7ccd
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ff0ff33ff3ff30ffc03c0ffffecff8ffe300fc3f
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 18133159217
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ccdcc3340ccd3033400cdc033430cd003c73330cc0c73030000c030300ccc300f1
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff033fc00fc30c3000fcc03f0c00cc00e3033b03f2300c803f230fcb3003
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 18165159217
noncomputable def c1035tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cdcc0c400f1c03c4f3f0000c033f0ccfc3f3f0
noncomputable def c1035tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff373fcd3ff37cfcd03f370fcd33f343fcd
noncomputable def c1035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1035tll c1035tlr
noncomputable def c1035trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00cc0fef03f8c3f2f00c803f2c0fcbc3f2
noncomputable def c1035trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fff03ff30fff30ff300fcf03f0c3fc03ff
noncomputable def c1035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c1035trl c1035trr
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1035t⟩
theorem c1035tll_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tll.values = true := by
  decide +kernel
theorem c1035tlr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tlr.values = true := by
  decide +kernel
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1035tll c1035tlr (by decide +kernel) c1035tll_closed c1035tlr_closed
theorem c1035trl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035trl.values = true := by
  decide +kernel
theorem c1035trr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035trr.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c1035trl c1035trr (by decide +kernel) c1035trl_closed c1035trr_closed
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 18305959237
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03c0fcff20fcb3f2ffcb0f1333700c00c000c03c7ccd
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 18305959257
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3340f1c3c4c0d003300c00c0c30f0c0031
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ffff2c00cc030fcb3f2f3340f2c3c8ff2
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 18305959337
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc03f00fc83003cc00c00f100334000c000c030303003030cd
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 18305959397
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc00030c00f3003003c430cd000c0000c3003003f2
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 2) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 18305959437
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703c00c0c3000f00f1
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fcff2f3343f2cfcbff2
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 18305959497
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03c0fcff20fcb3f2ffcb0f1333703c00c003c03c7ccd
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 18305959537
noncomputable def c1042tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cb68014bb401dd7bdeeb00095ef7bac04960052ed007752f7bac000000006000770008bac00240a5eeb000952f7bac
noncomputable def c1042tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5a0a5eed24b68297bb45b5a0a5eed01258297bb45b5a0052ed1ad68014bb43b960a5eed1cb68297bb4
noncomputable def c1042tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522890718132) c1042tlll c1042tllr
noncomputable def c1042tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24b6def7bb43b977bdeed0125def7bb472db7bdeed16d6d2f7bb404974bdeed1cb6d2f7bb492db4bdeed1ad6d2f7bb4
noncomputable def c1042tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe000dc54000000328100017bc4a0400052f78c86b5b7bdeed000381178b8000f7bde2e00005ef78c8
noncomputable def c1042tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569507474356) c1042tlrl c1042tlrr
noncomputable def c1042tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023765609396) c1042tll c1042tlr
noncomputable def c1042trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7752f75c701dc000163e4b68000a230024045d71c0005e2538200008bc64740005ef191d00000194e08ee58000403
noncomputable def c1042trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b5a0051b7dcb680146df92da0051b7dad68000a5301dd7bdd71c0095ef75c75b5a000294c12580086df
noncomputable def c1042trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2502915527) c1042trll c1042trlr
noncomputable def c1042trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cb6d2f76df6b5a0a5db7cee5d2f76df04974bddb7e4b682976df3b960a5db7c12582976df72da0a5db7d6d682976df
noncomputable def c1042trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5b7bddb7e4b6def76df5b5b7bddb7c125def76df5b5b4bddb7dad6d2f76df3b977bddb7dcb6def76df
noncomputable def c1042trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522977629919) c1042trrl c1042trrr
noncomputable def c1042tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844285884127) c1042trl c1042trr
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039079189) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ef7a5ee0a5c08b8014bde200200018000), (unpackWindows 10 3 5 0x900ee6b5ab6b64b6b96d0496772c0038000), c1042t⟩
theorem c1042tlll_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tlll.values = true := by
  decide +kernel
theorem c1042tllr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tllr.values = true := by
  decide +kernel
theorem c1042tll_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522890718132) c1042tlll c1042tllr (by decide +kernel) c1042tlll_closed c1042tllr_closed
theorem c1042tlrl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tlrl.values = true := by
  decide +kernel
theorem c1042tlrr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tlrr.values = true := by
  decide +kernel
theorem c1042tlr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569507474356) c1042tlrl c1042tlrr (by decide +kernel) c1042tlrl_closed c1042tlrr_closed
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023765609396) c1042tll c1042tlr (by decide +kernel) c1042tll_closed c1042tlr_closed
theorem c1042trll_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042trll.values = true := by
  decide +kernel
theorem c1042trlr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042trlr.values = true := by
  decide +kernel
theorem c1042trl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2502915527) c1042trll c1042trlr (by decide +kernel) c1042trll_closed c1042trlr_closed
theorem c1042trrl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042trrl.values = true := by
  decide +kernel
theorem c1042trrr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042trrr.values = true := by
  decide +kernel
theorem c1042trr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522977629919) c1042trrl c1042trrr (by decide +kernel) c1042trrl_closed c1042trrr_closed
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844285884127) c1042trl c1042trr (by decide +kernel) c1042trl_closed c1042trr_closed
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039079189) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 18305959577
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd3037c0d033703c03c7c3000c0c3000f30f1
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fffcb003300c3f2cfc8cf203cb0f2f3c8ff2
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 18305959597
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd003c40cf10c334033c000c00330300f0c33c
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cff3cc3300fc0cc3cc00c30c3cc30c3cc3
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 18437159217
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03c0fc00e3fcbff2c03bccd0fcb0f100c00f133373f2
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 18453159217
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc03f300383003cc00c30cd00fc800f1000c0303000334000e
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 18469159217
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd33370f100c0c3003c40cd
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fc03ecfc8ff2ffcb03e
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 18625959217
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cf03fcfc8ff2ffc8ccdf3340f100c3c30c3c43f2
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 18945959237
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cf03f3fc83f2cfcbff233340f1c3c40cc00c000cc333ccd
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 18945959297
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fffcb3f23fc8c33f3370f133370cc00c00cc03c43f2
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 18945959337
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33343ccd033c4cfcc003c430cd30f30c0cc00f300f30000c033300fcc00fcc
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfccf3f00cff3ff3300fcc33fccfcf3cf30cfcf30f3cc0cc30f30f3cc3ff3
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 18945959397
noncomputable def c1052tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33f0cc03330cccc0c33330cc000c00cf030330f0cc
noncomputable def c1052tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff303fcccff30ffccfcf300fcc0cf3333cc3cf30cfcc
noncomputable def c1052tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1052tlll c1052tllr
noncomputable def c1052tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc0ff2cc0ccf0330cf343fcd00fc430cd0f33403f2
noncomputable def c1052tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cf30f33c3cff0f30fccf3f330cccf333303ccc30f3
noncomputable def c1052tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c1052tlrl c1052tlrr
noncomputable def c1052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1052tll c1052tlr
noncomputable def c1052trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3ccfccf3f33f3cffcf30cfcff3f3
noncomputable def c1052trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff333f3ccfff33f00cfcc33fcc0fcf03ffc0fc333f
noncomputable def c1052trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c1052trll c1052trlr
noncomputable def c1052trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3fcf0fffc3fcccffffcfcc0ff0fcff3f3f3fcff30ff
noncomputable def c1052trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff33fff3fff3fffcf3ffff3fcc3ffccffff3ff
noncomputable def c1052trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64767) c1052trrl c1052trrr
noncomputable def c1052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53055) c1052trl c1052trr
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3300), c1052t⟩
theorem c1052tlll_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tlll.values = true := by
  decide +kernel
theorem c1052tllr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tllr.values = true := by
  decide +kernel
theorem c1052tll_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1052tlll c1052tllr (by decide +kernel) c1052tlll_closed c1052tllr_closed
theorem c1052tlrl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tlrl.values = true := by
  decide +kernel
theorem c1052tlrr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tlrr.values = true := by
  decide +kernel
theorem c1052tlr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c1052tlrl c1052tlrr (by decide +kernel) c1052tlrl_closed c1052tlrr_closed
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1052tll c1052tlr (by decide +kernel) c1052tll_closed c1052tlr_closed
theorem c1052trll_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trll.values = true := by
  decide +kernel
theorem c1052trlr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trlr.values = true := by
  decide +kernel
theorem c1052trl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c1052trll c1052trlr (by decide +kernel) c1052trll_closed c1052trlr_closed
theorem c1052trrl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trrl.values = true := by
  decide +kernel
theorem c1052trrr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trrr.values = true := by
  decide +kernel
theorem c1052trr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64767) c1052trrl c1052trrr (by decide +kernel) c1052trrl_closed c1052trrr_closed
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53055) c1052trl c1052trr (by decide +kernel) c1052trl_closed c1052trr_closed
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 18945959437
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fffc8c33cfcbccd0fc8ff2c3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
