import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part042
noncomputable def c718M : Machine 4 := unpackMachine4 876388687
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32ff340320f34ccdf334fcd03c4f3c00c4f000000c0030f000d
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3fffbf3ef3fbc330cfbff2f0fbcf2fcc8cf23fc8f3e
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 879588687
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33400d33340310000c0030f00f1
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3ef0cbc3e0cfbf3e
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 889188687
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff34032f3340cd3334fcd03c4f3c00c4f000000c0030f000d
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cfcfefffbf333cfbc3e0cfbcf20ccbf32ffcbf3e
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 12546788687
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40f133f0ffc00c4cc030f0f000000c000300f3c
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3fccf303fc0f3c3ff33f3cc0330c34032f0cc00f
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 25346788687
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c400d00c4cfc3ff033130f03c03f00f000000c003300f3c
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3f3ffcff3300cbc33f3cfc3f
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 1093988687
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4fc030f0f3c0300cc00000c003c003c0
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33f34032003430d333430e
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 1097188687
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccccd00c830e00c40f10000c0030f000d
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 1109988687
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc30e3f34032f0cc00d00c40f130f00003000f003cf0ccd
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 1113188687
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc30e3f34032f0cc00d00c40f130f00003000f003cf0ccd
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 1116388687
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc30e3f34032f0cc00d00c40f130f00003000f003cf0ccd
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 1119588687
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4c3c0000c003c00f3c
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc0333f340320c3bc33
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 1125988687
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f0f3c00c4cc00000c003c00fc0
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cc0320c34ccd3f3433e
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 1129188687
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccf3efcf80323337ccd0cfbcf103c4cf1f0f00003000c3c00c400d
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 1132388687
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10034ccd30f0f3c0000c003c00031
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccff200c833233c833e
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 1135588687
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10034ccd30f0f3c0000c003c00031
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3300c83320cfbf33
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 1141988687
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf00310300cc00000c003c00fc0
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33f34032003430d333433e
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 1145188687
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc33e3f34032f0cc00d00c40f130f00003000f003cf0ccd
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 1161188687
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc340f1003700d30f0f3c0000c003c00031
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfcef0cff330cc8f32c33403230c8cce
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 1173988687
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f3c00c40f13c00c3c0000c000c0033c
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3333383ce3f3bf33
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 1177188687
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccfce00c8ccef0cc00d00c40f130f00003000f003cf030d
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 1180388687
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccfce0c38ccef0cc00d00c40f130f00003000f003cf0032
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 1193188687
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd30c7c3103c4c3c0000c00f000031
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3ef03403200fbc3e
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 1196388687
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8032f0c8fcdf3343cdff3400d00c40f130f00003000f003cf0ccd
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfffef3f8ffef0cff3e0cf8f3effc8cf2f3c8ff2f0f8cfe
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 1209188687
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4c3c0000c003c00f3c
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccffe00c833233fbc33
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 3778788687
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc340f1003700d30f0f3c0000c003c00031
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ff33f3ccccf0cc8f32c33403230cbc33
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 8898788687
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f3c00c40f13c00c3c0000c000c0033c
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffccccf0f3fcf3f0cff3333ccff3
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 10178788687
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333ff3300cbc33f3cc00d00c40f130f00003000f003cf030d
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 21698788687
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc00d00cbc330ff00310000c0030f00f1
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 22978788687
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4c3c0000c003c00f3c
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333fff3300c8332f0cfcf3
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 16655588767
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c40f10034c3c0000c003c00f3c
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3fc80ce00fcf3200c8c320cc8cf2
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 2607588767
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x334000d300340cf1003c4c0f1333c400310ccf3333c0c0f000000c0033000cc0f0c031
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc3f300f0cc3cccfe303f80cfe0c03f333200cc833320c0c80ccd333340032cc0c800fe
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 16645988787
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30380ff00c800d303400e30c4c3c00c4c000003000f0000f1
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 18306788787
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc032f00cc3f00c40f10000c0030f000d
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 18946788787
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200c40f10034cfc0000c0030f3cfc
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 70308647
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe030c00d303403200f00310000c00f000c31
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 73508647
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe030c00d303403200f00310000c00f000c31
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 76708647
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe030c00d303403200f00310000c00f000c31
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 79908647
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c33034032003803130c7c000000c0000f000d
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 86308647
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe030c00d303403200f00310000c00f000c31
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 89508647
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe030c00d303403200f00310000c00f000c31
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 92708647
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe030c00d303403200f00310000c00f000c31
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 95908647
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c33034032003803130c7c000000c0000f000d
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 102308647
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403200f00310000c00f000c31
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 105508647
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403200f00310000c00f000c31
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 111908647
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f803c00c4c000003000f000c31
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 118308647
noncomputable def c763tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3000c03300f000000c00f003f00
noncomputable def c763tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c7cfc00c40fcf0f033cfcf0cfc
noncomputable def c763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c763tll c763tlr
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3ef0f80323c37f0d00fbc0d0034c0d33c43313cc7f31f3c430d
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763tll_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tll.values = true := by
  decide +kernel
theorem c763tlr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tlr.values = true := by
  decide +kernel
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c763tll c763tlr (by decide +kernel) c763tll_closed c763tlr_closed
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 121508647
noncomputable def c764tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf30003c30f0f000000c00f003f00
noncomputable def c764tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc4c313cf3f3c00c7c31
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c764tll c764tlr
noncomputable def c764trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdfc340cd3337c0df3c400d3034f0d
noncomputable def c764trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcfbc3e0cc803e30f833e
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c764t⟩
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tll.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tlr.values = true := by
  decide +kernel
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764trl.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764trr.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 124708647
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303c8c0d00c803e30c40fc00c7c000000c0000f000d
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 127908647
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403200f00310000c00f000c31
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 7747108667
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033ccf230c8f323fc800d0cf00313c00000300030000f0032
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 9027108667
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33100f033c00c4cc00000c003c00fc0
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc80c3033cf320c3403230c8cf2
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 10307108667
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033ccf20cc8f323fc803200c400d00f00003000f000cf0c32
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 11587108667
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4fc000f033c0300cc00000c003c003c0
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c303030c0cf3cc8cf20c3403230c8ff2
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 20547108667
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc403c0cf003133003c00000c003c00fc0
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc80c303fcf320c3403230c8cf2
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 70308687
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d003803c00c4c000003000f000c31
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 73508687
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d003803c00c4c000003000f000c31
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 76708687
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d003803c00c4c000003000f000c31
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 79908687
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c30038c0d00c800330c403c00c4c000003000f00000d
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 86308687
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d003803c00c4c000003000f000c31
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 89508687
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d003803c00c4c000003000f000c31
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 92708687
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d003803c00c4c000003000f000c31
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 95908687
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c30038c0d00c800330c403c00c4c000003000f00000d
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 102308687
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f803c00c4c000003000f000c31
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 105508687
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f803c00c4c000003000f000c31
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 111908687
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f803c00c4c000003000f000c31
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 118308687
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4003c030f030c000300c0c03c300c3000f000fc003c000000030000300033000f300
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c3c030cc0c0c3e030c8003e0c00c330d0f034030d000343c3100cc433310c0340032
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 121508687
noncomputable def c784tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2158014eab4bd60053aad2f5b800052844ee00014a215b800052844e0053aad11380000528856000014a0004014e99c0000000040000280005080010e6ba672f580000528
noncomputable def c784tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a04000000a71544eee6baad215bb9aeab4bd6ee6baad215839aeab4bd60e6baad2f5b814eab444ee053aad215b814eab444e0e6baad000bb9aeab4
noncomputable def c784tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3088378548) c784tlll c784tllr
noncomputable def c784tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5eaa736f0677aa9cdbc10226a736f0670aa9cdbc1ac2aa736f0417a800abc19dea002af0670a800abc10000d736e84089800abc1ac2a002af06b7a800abc1
noncomputable def c784tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9dea0029d76b7a800a75d9c2a0029d76b0a800a75d05ea0029d7677ab5cdbc1adead736f06b0ab5cdbc10226d736f0670ab5cdbc105ead736f04089800a75d
noncomputable def c784tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987864677313) c784tlrl c784tlrr
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43834273) c784tll c784tlr
noncomputable def c784trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5ead735d7677ab5cd75d0226d735d7670ab5cd75dac2ad735d7677aa9cd75dadeaa735d76b0aa9cd75d0226a735d7670aa9cd75d05eaa735d7400035cd75d
noncomputable def c784trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbd6e0539b5913839ae6d6002e0539b5913b814e6d6856e0539b59138014e6d685600539b58004014e6ce00000538e0800039ae3820010e6b9b3af58014e6d6
noncomputable def c784trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987877259101) c784trll c784trlr
noncomputable def c784trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5ea002a0ee77a800a83b0226002a0ee70a800a83bac2a002a0eef5bb9ae6d60000a71d00d13bb9ae6d6bd60e6b9b5800bb9ae6d6856ee6b9b5800035c7403
noncomputable def c784trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9dead7360eeb7ab5cd83b9c2ad7360eeb0ab5cd83b05ead7360ee77aa9cd83badeaa7360eeb0aa9cd83b0226a7360ee70aa9cd83b05eaa7360ec089b5cd83b
noncomputable def c784trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987820886075) c784trrl c784trrr
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2291425535702) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43833181) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1cd7014e6b9aa7340050000), (unpackWindows 15 3 5 0x17ade15ba277002f5bd677a82f5ac2b3854089deb0856089c00040000), c784t⟩
theorem c784tlll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlll.values = true := by
  decide +kernel
theorem c784tllr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tllr.values = true := by
  decide +kernel
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3088378548) c784tlll c784tllr (by decide +kernel) c784tlll_closed c784tllr_closed
theorem c784tlrl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlrl.values = true := by
  decide +kernel
theorem c784tlrr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlrr.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987864677313) c784tlrl c784tlrr (by decide +kernel) c784tlrl_closed c784tlrr_closed
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43834273) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trll.values = true := by
  decide +kernel
theorem c784trlr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trlr.values = true := by
  decide +kernel
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987877259101) c784trll c784trlr (by decide +kernel) c784trll_closed c784trlr_closed
theorem c784trrl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trrl.values = true := by
  decide +kernel
theorem c784trrr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trrr.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987820886075) c784trrl c784trrr (by decide +kernel) c784trrl_closed c784trrr_closed
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2291425535702) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43833181) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 127908687
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320034c0d00f803c00c4c000003000f000c31
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 233508407
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0d00c803e00c4c310000c00f00000d
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 7916708407
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033c03e33c8ff20cf8c3200340323c00000300030000c4f32
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 20716708407
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc340310cc400d33003c00000c003c00fc0
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cf80c303fcff230c8f3233c803e
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 249508427
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e030cc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 249508627
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c00d303403230f00310000c00f0000f1
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 249508647
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x340f1f3c7c31fcf0031fcc7c3cf300c3c3c000003003c00fc00f3c
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cfbf3ef0f803e30f833e00c8ccdf337f0df034f0d0334332
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 15638308407
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc0d00c800e00c4c310000c00f00000d
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 15670308407
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3100cc400310c300f0c00c0c4fc003cc00f0000000030000f00000c0
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f000f80c3e0030c330d000c83c0d00034300d00c340c32
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 15676708407
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff030c0f200f83c33034c310037c000000c0000c4032
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 22019108447
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc00c3000fc003200034c00d0c0c800f1000c4c0310c03000000c00330000c33003f1
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 2) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 22019108667
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f100343cd30f0f3c0000c003c00031
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff00fc33f33ffff20ccbf32f3c80c3
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 710308427
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380f30034c0d00c8c0c00c4c000003000f000c31
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 713508427
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380f30034c0d00c8c0c00c4c000003000f000c31
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 716708427
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380f30034c0d00c8c0c00c4c000003000f000c31
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 719908427
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc0320034c0d0038c0c00c4c000003000f000c31
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 726308427
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380f30034c0d00c8c0c00c4c000003000f000c31
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 729508427
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380f30034c0d00c8c0c00c4c000003000f000c31
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 732708427
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380f30034c0d00c8c0c00c4c000003000f000c31
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 735908427
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc0320034c0d0038c0c00c4c000003000f000c31
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 742308427
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80f30034c0d00c8c0c00c4c000003000f000c31
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 745508427
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80f30034c0d00c8c0c00c4c000003000f000c31
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 751908427
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3303cc0320034c0d00f8c0c00c4c000003000f000c31
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 758308427
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf300c0c03030c033033003c00c000003000f003f00
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc30d3c340323cc400d00c4c310cc4c0d
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 761508427
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e03ccc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 767908427
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80f30034c0d00c8c0c00c4c000003000f000c31
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 1987108447
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d00c8031c0c400dc030c0c0000c000033c0c
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc3cccf330cbc3203cfcf3
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 3267108447
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800dc034032f0300310000c003033031
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333ccf3f0c80f3c3cfcf3
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 5827108447
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c800dc034032f0300310000c003033031
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf33cfcf300cc0f3c3cc00f
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 8387108447
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x31300c4300cccc0330c00f0333c0000c0330000000030000f0003300
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00cf000c830320f0c80c0d33034000d330c4c33130034c30d
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 9667108447
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c43c0ccc300300c000c73c00ccc0330000000030000f00030c0
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00cf0c0c80c320f0c8030d30c34c00d30cc4000d330340032
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 10947108447
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4000d000c4c031303c7300c0cc3330000000030000c033330c
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf033cc00cf3033c3332ccccb3032000c8303200cc800f3
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 12227108447
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c43c0ccc300300c000c73c00ccc0330000000030000f00030c0
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00cf030c83c3200cccc30d000c8cc0d00034c00d00c343032
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 14787108447
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800dc034032f0300310000c003033031
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fccf3f0c80f3c3cfcf3
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 21187108447
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x31300c4300c0cf0333c00f0333c00cfc0330000000030000f00003c0
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003fc0c32000c830320f0c8cc0d03c34000d03cc4cf3130034cf0d
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 22467108447
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00ff000c8000d300343032300c430cc000c730000000030000c03003f1
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 23747108447
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d000c4c03100034300c000003000cc00033cc
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff003cc0ff3003fc33323333400320c0c803f2
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 25027108447
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c3300fc00000c003c00c0c
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330dc33400dc03430dccc70f1ff30031c0c73f1
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0f3c3cccf3f0c8f3200cb03230cbf32
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3fcfff303ffcff
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 1987108487
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c0c400dc034c0cf03000c0000c00c030031
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3033f0cf03cf0f3f0c8033c0cccf3
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 3267108487
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800dc034032f0300310000c003033031
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc3cccf3f0cb03303cfcf3
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 5827108487
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c034032c0c8031c0c4c0c0000c00f03000d
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf33cfcf3c0cc0f3c3cc00f
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 8387108487
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x31030c4300cccc0330c00f0333c0000c0330000000030000f0003300
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00cf300cccc3330ccc00320c0c8cc0d300340c0d30c343c32
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 9667108487
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x331000343c0ccc300300c000c73c00ccc0330000000030000f00030c0
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00cf300cccc3330ccc3032030c8c30d33034030d000c83c32
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 10947108487
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc83032000c4000d30037300c0cc3330000000030000c033330c
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf333cc00cf3033c00f3303cf333200cc83332300cc0cf3
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 12227108487
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xd300343c0ccc300300c000c73c00ccc0330000000030000f00030c0
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00cf330cc033330ccc0c320f0c8003200c34c30d0c0c8c033
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 14787108487
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800dc034032f0300310000c003033031
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc3cccf3f0cb03303cfcf3
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 21187108487
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3103cc4300c0cf0333c00f0333c00cfc0330000000030000f00003c0
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003fccc330f0c8c03333ccc00320c0c80f0d30034cc0d33c340c32
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 22467108487
noncomputable def c832tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf55af9ebd90056be7af64b55af9ebd92d56815af646fab3d3fd30056815af64f55a056bd91beaab4ff4c6faa00014a136aab4ff4c0012f9c2c700000000100000a00014200048150b1c4daa00014a136acf4ff4c
noncomputable def c832tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4dab3d65be5beaab596f9000b3d65be4002ab596f92b7da7cf556adf69f3d554daaad65be6adf000ad55026c002b554adf000ad550000002a054002cf4ff7400000008a0400069fd2810001a7ce05409b69f3d55
noncomputable def c832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 716504948) c832tll c832tlr
noncomputable def c832trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4daaad3e6dc0004f4fea7000aad3e6dc0004e07483f55af9e9fe80002a074830000ad3fa9c056be7a7fab55a0569febd56815a7fa0012f9e9f6800001503820000f9c0e08004815a7da015a0569fead56be7a7fa
noncomputable def c832trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2adf69f3aebab7c002abacadf69f3aeb026da7ceb0fd5f3e7acbf026c002ab0cadf000aaeb017cf9eb2fed5f015acbff57c056b2fdbeacf4f9b7000b3d3e6dd36acf4f9b7017c056b2fed5f3e7acbf
noncomputable def c832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1918419401143) c832trl c832trr
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1918457190137) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3e7a02b5a7cdf3801509e9ead3c0050000), (unpackWindows 11 3 5 0x156f8adf01366faa9b57d56daad015a00240028000), c832t⟩
theorem c832tll_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tll.values = true := by
  decide +kernel
theorem c832tlr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tlr.values = true := by
  decide +kernel
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 716504948) c832tll c832tlr (by decide +kernel) c832tll_closed c832tlr_closed
theorem c832trl_closed : every (GhostNGram.checkLocal c832M c832S 2) c832trl.values = true := by
  decide +kernel
theorem c832trr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832trr.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1918419401143) c832trl c832trr (by decide +kernel) c832trl_closed c832trr_closed
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 2) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1918457190137) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 23747108487
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x320c0c8003100034c00d0c03033cc000003000cc0003fcc
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffc00ff303fcc3ff300cc00f30cfc80ff20ffc80ff3
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 2) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 25027108487
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f33c0c0000c003030ccc
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc32f0c8032c0c400dc037032
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c834tll c834tlr
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fff03f3fcfff30fcf0f333cfcf3cfcc0ff
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 745508567
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc00d303403230300310000c00f000c31
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 751908567
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303ccc0d00c803e30300310000c00f00000d
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 710308627
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c800e30f00310000c00f00000d
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 713508627
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c800e30f00310000c00f00000d
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 716708627
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c800e30f00310000c00f00000d
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 719908627
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303ccc0d00c800e30f00310000c00f00000d
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 726308627
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c800e30f00310000c00f00000d
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 729508627
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c800e30f00310000c00f00000d
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 732708627
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c800e30f00310000c00f00000d
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 735908627
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303ccc0d00c800e30f00310000c00f00000d
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 742308627
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c803e30f00310000c00f00000d
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 745508627
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc00d303403230f00310000c00f000c31
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 751908627
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303ccc0d00c803e30f00310000c00f00000d
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 758308627
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0300cc0f300f000000c00f003f00
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c3403200f8c0d00c4331003430d
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 761508627
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc00d303403230f00310000c00f0000f1
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 764708627
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df0340313ff3ffc0037c3c33f3c000000c0030f3cfc
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccffef3f83fefffbc3e03f803e03c83f230f8cfe
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 767908627
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c803e30f00310000c00f00000d
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 710308647
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc0ef0380323037c0d003bc3100c4c31f000000c000c0030f000d
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 716708647
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c7c310034c3c0000c00f003c3c
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333ccc0e00cb032003bc0e
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 726308647
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c7c3c00c403c0000c00f000c3c
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0ef0380320034c0df03400e
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 729508647
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0380f3003bc0d00c8c0e0034031f0c7c000000c0030f0c0d
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 732708647
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0380f3003bc0d00c8c0e0034031f0c7c000000c0030f0c0d
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 742308647
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f80f300fbc0d00c8c3e0034031f0c7c000000c0030f0c0d
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 745508647
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330fbc3e00c8c0df03403ef0c403130c7c000000c0030f000d
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 751908647
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc33f0ccc3e00c803ef0f8c0df0c400d30f00003003c0000c7c0d
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 758308647
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfc03f0cfc3cf0c3cf0f3f3c3303f000303c000000c003c03cc0
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330fbc3e00c8f0dfc3403ef03400d3037f31f0c4331f3c430d
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 761508647
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x340f1f3c7c31fcf0031fcc7c3cf300c3c3c000003003c00fc00f3c
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33cfbf3ef0f803e30f833e00c8ccdf337f0df034f0d0334332
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 764708647
noncomputable def c862tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3fc030f3c3c3c03f000000c00f003cc0
noncomputable def c862tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37f31f3c7ff1fff003133f3cfc3ff3c31
noncomputable def c862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c862tll c862tlr
noncomputable def c862trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f20fc803ef337fcdf034f0dfc34032
noncomputable def c862trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccffefff80f333fbcfe3cfbf3e03f83fe
noncomputable def c862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c862trl c862trr
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c862t⟩
theorem c862tll_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tll.values = true := by
  decide +kernel
theorem c862tlr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tlr.values = true := by
  decide +kernel
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c862tll c862tlr (by decide +kernel) c862tll_closed c862tlr_closed
theorem c862trl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862trl.values = true := by
  decide +kernel
theorem c862trr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862trr.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c862trl c862trr (by decide +kernel) c862trl_closed c862trr_closed
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 5827108667
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c800dc034032f0f00310000c0030f3031
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf33cfcf300cc0f3c3cc00f
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 8387108667
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8f3c00c400d3c00c3c0000c000c0033c
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03ccccf0f3cff2fcc8cf2f3cbff2
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 9667108667
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0f3333fcf2f0cbf32ffc830d00c400d30f00003000f003cf0032
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 12227108667
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80310034c3c0000c003c00f3c
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 22467108667
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340310034c3c0000c003c00f3c
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0f333ffcf2f0c8332fccbff2
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 710308687
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c7c0000030003000c3c
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0ef0cc00e3037c0d00c8c0e
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 716708687
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d00c400d3034c3c0000c00f003c3c
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cfc0ec0c800e303bc33
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 726308687
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x37c3c00c403c0000c00f000c3c
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc33f0ccc0ef034032003bc0e
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 729508687
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f33038032003bc0e30340310037c000000c0030f3c0d
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 732708687
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f33038032003bc0e30340310037c000000c0030f3c0d
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 742308687
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f330f803200fbc3e30340310037c000000c0030f3c0d
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 745508687
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc3ef0cc03ef03403230f800d30c7c3130f00003003c0000c4c0d
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 751908687
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330cfc3330f803200fbc3e30340310037c000000c0030f3c0d
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 761508687
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c34c0df0340f1fcf00310037c3cf300c3c3c000003003c00fc00f3c
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fccc0f3fcf833e3cfbc3330f833200fbccd0334ccd00cbc3e
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 745508767
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f80f3303403200f803130c7c000000c0030f000d
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 783908407
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303ccc0d00c800e00c4c310000c00f00000d
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 799908407
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303ccc0d00c800e00c4c310000c00f00000d
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 809508407
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c803e00c4c310000c00f00000d
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 815908407
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330cfc3330f803200fbc3e3037c310037c000000c0000c7c0d
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 825508427
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e03ccc0d03c400d00c8c0c00c4c000003000f000c31
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 825508467
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d0034c0df034f0c00c4f000000c0030300f1
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff330f8f3e03cf332c3cb032f3340320cc803e
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 825508487
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f1cc3c40031cc0c400f10c030f00c0000030003c003f00c
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c033003ccc03ef00f8c033cc0340032fc3c4000d0c034003e
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 825508627
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc00d303403230f00310000c00f0000f1
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 825508647
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x340f1f3c7c31fcf0031fcc7c3cf300c3c3c000003003c00fc00f3c
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33cfbf3ef0f803e30f833e00c8ccdf337f0df034f0d0334332
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 825508687
noncomputable def c887tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3cc030f0f000000c00f003f00
noncomputable def c887tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037cf10037f31fcf0031f0c40f1
noncomputable def c887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c887tll c887tlr
noncomputable def c887trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf80320cc8ccd3c37f0d0337ccd
noncomputable def c887trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3303cff3ef0f833e3cfbc33
noncomputable def c887tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c887trl c887trr
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c887t⟩
theorem c887tll_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tll.values = true := by
  decide +kernel
theorem c887tlr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tlr.values = true := by
  decide +kernel
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c887tll c887tlr (by decide +kernel) c887tll_closed c887tlr_closed
theorem c887trl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887trl.values = true := by
  decide +kernel
theorem c887trr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887trr.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c887trl c887trr (by decide +kernel) c887trl_closed c887trr_closed
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 838308407
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380f33034032003803130c4c000003000f00000d
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 8521508407
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc31330c40031ccc0330c0300c73c0000c0330000000030000f0003300
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00cf0f0c8300e0f038c30d000c80c0d00034c00d330343032
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 9801508407
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33130cc4c031cc3000031330c73c00ccc0330000000030000f00030c0
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00cf0f0c8300e0f03800320c0c8030d30034cc0d30c340c32
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part042
