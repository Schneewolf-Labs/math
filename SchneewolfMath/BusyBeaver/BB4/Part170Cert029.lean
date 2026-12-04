import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c2121M : Machine 4 := unpackMachine4 718229277
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16318c080005ac630203b53ccf356b050003ca503b43ccf35400018c63020000000ca05daae6799d803aa000e1920a4800018000000000600aa4800018076aa01e67600550003ca5
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b53cdaacc0070079adbac14000120c0076679b6a0154000120c0ed0f36ab303aa3cd9909d580079b2a00013cdace80000f36716000a0001439d58000050e000a01e6ca800766ccd56
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107832066) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xccf201e679b0f36cdad3ccc799dac6b18c63180018000), (unpackWindows 8 3 5 0x3b40755d58000eac1402a80028000), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107832066) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 718229337
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff303ccc0cf300f0ccffc0030c0c3333cf0cfcc330f0cf0c00030cc0c00c30cccc333f0
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff333ccc03f3330cc0f0e300ccc3330c03833c20ff08c3fd303f4ccfd33ff43c0e
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 718229357
noncomputable def c2123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c2123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b3fd000b00203f70fdc0f433dccf43fd
noncomputable def c2123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2123tll c2123tlr
noncomputable def c2123trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e303b3c23f0800ec308cc2cc08f0203083c2
noncomputable def c2123trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3c0cc333cc38f0e00cf333
noncomputable def c2123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2123trl c2123trr
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2123t⟩
theorem c2123tll_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tll.values = true := by
  decide +kernel
theorem c2123tlr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tlr.values = true := by
  decide +kernel
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2123tll c2123tlr (by decide +kernel) c2123tll_closed c2123tlr_closed
theorem c2123trl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123trl.values = true := by
  decide +kernel
theorem c2123trr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123trr.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2123trl c2123trr (by decide +kernel) c2123trl_closed c2123trr_closed
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 718229377
noncomputable def c2124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c2124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302000b00230083fdc3c40fdc3f73fd
noncomputable def c2124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2124tll c2124tlr
noncomputable def c2124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ec038c0e0c38fc23c083c2cf0800e
noncomputable def c2124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf33300cf0330ccc0f3
noncomputable def c2124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2124trl c2124trr
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2124t⟩
theorem c2124tll_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tll.values = true := by
  decide +kernel
theorem c2124tlr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tlr.values = true := by
  decide +kernel
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2124tll c2124tlr (by decide +kernel) c2124tll_closed c2124tlr_closed
theorem c2124trl_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124trl.values = true := by
  decide +kernel
theorem c2124trr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124trr.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2124trl c2124trr (by decide +kernel) c2124trl_closed c2124trr_closed
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 718229477
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf08300ef03f433c2ccf0800f1c03c430fc000c33030cc3f0c0fd
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f330fccc033f00cc03f3f3c383f0e03c3b0f0e33c3b3f0e
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 2) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 718229557
noncomputable def c2126tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc30f0f3c33f0cf000c0c303cc0ff0
noncomputable def c2126tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302000b00230083fdc3c40fdc3f73fd
noncomputable def c2126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2126tll c2126tlr
noncomputable def c2126trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ec038c0e0c38fc23c083c2cf0800e
noncomputable def c2126trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf33300cf0330ccc0f3
noncomputable def c2126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2126trl c2126trr
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2126t⟩
theorem c2126tll_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tll.values = true := by
  decide +kernel
theorem c2126tlr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tlr.values = true := by
  decide +kernel
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2126tll c2126tlr (by decide +kernel) c2126tll_closed c2126tlr_closed
theorem c2126trl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126trl.values = true := by
  decide +kernel
theorem c2126trr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126trr.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2126trl c2126trr (by decide +kernel) c2126trl_closed c2126trr_closed
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 3278389217
noncomputable def c2127tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc003103c7cf000c0c3033c0ff0
noncomputable def c2127tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23ff4c0203083fd00f40fdc3f73fd
noncomputable def c2127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2127tll c2127tlr
noncomputable def c2127trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cf38fcec0ccccecf08fc230383ce
noncomputable def c2127trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c30f3ccc00fc03f30f
noncomputable def c2127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2127trl c2127trr
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2127t⟩
theorem c2127tll_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tll.values = true := by
  decide +kernel
theorem c2127tlr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tlr.values = true := by
  decide +kernel
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2127tll c2127tlr (by decide +kernel) c2127tll_closed c2127tlr_closed
theorem c2127trl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127trl.values = true := by
  decide +kernel
theorem c2127trr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127trr.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2127trl c2127trr (by decide +kernel) c2127trl_closed c2127trr_closed
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 4558389217
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf08002030b3fdc3f43fd3ff70f1ffc00f1f3c003030c0cf03fc00fd
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f30f033c00fccccf330c3f033cf380330338fc20038c0e0f38333
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 8398389217
noncomputable def c2129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fdccfc33ff0003c73c30000c33030030c33f30
noncomputable def c2129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f300cccc3333ccc300e33ff433c20ff083c0e
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2129t⟩
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tl.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tr.values = true := by
  decide +kernel
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 10958389217
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f4ccfd003c43ff0cffc000fd0cfc33c30cfcc33030000c030300f0c333f0
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccc0f0f330cc0033300cc0f330c0380fc20ff0803c233ff40c020cf083c0e
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 14798389217
noncomputable def c2131t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3303cfc300e0cf080fc2300cc00f1303f433f0000c330300ffc00ffd
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2131t⟩
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131t.values = true := by
  decide +kernel
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 16078389217
noncomputable def c2132tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf13fc70f1f0c40f133c4ff0ffc0cf000c0c30f3c0c31
noncomputable def c2132tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc2fff7c020f083fdcff70fd30f40fd33f4ffd
noncomputable def c2132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2132tll c2132tlr
noncomputable def c2132trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333ccf0333f3bfce0ccfcce0f380ce303bc0ec33b3ce
noncomputable def c2132trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3fffcfc0ffc3fc33fccfcc3f00ff03ff0fcf3f
noncomputable def c2132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2132trl c2132trr
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2132t⟩
theorem c2132tll_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tll.values = true := by
  decide +kernel
theorem c2132tlr_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tlr.values = true := by
  decide +kernel
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2132tll c2132tlr (by decide +kernel) c2132tll_closed c2132tlr_closed
theorem c2132trl_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132trl.values = true := by
  decide +kernel
theorem c2132trr_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132trr.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2132trl c2132trr (by decide +kernel) c2132trl_closed c2132trr_closed
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 17358389217
noncomputable def c2133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ff003c7cf000c0c3033c0ff0
noncomputable def c2133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf08cc20f08ffdc3f43fdcff4c02
noncomputable def c2133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2133tll c2133tlr
noncomputable def c2133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0330ccf3ce3038cce0f38fce
noncomputable def c2133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c2133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2133trl c2133trr
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2133t⟩
theorem c2133tll_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tll.values = true := by
  decide +kernel
theorem c2133tlr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tlr.values = true := by
  decide +kernel
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2133tll c2133tlr (by decide +kernel) c2133tll_closed c2133tlr_closed
theorem c2133trl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133trl.values = true := by
  decide +kernel
theorem c2133trr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133trr.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2133trl c2133trr (by decide +kernel) c2133trl_closed c2133trr_closed
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 21198389217
noncomputable def c2134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd00ff43ff0003c403f1033c03cf0000c330300c3c033f0
noncomputable def c2134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0f33300fc0f3f0c3383cce0cf080fc20c038c033
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2134t⟩
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tl.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tr.values = true := by
  decide +kernel
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 718709237
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033ffc8c0ecfcb0fd0fc8ff2c3c7ccc03c700c00c0c3033300fd
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 718709277
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0e00cfff2cfc8ff2c03b0fdc3c40fdf33003030c0ccc03c43f2
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 718709337
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c330fccc0cc333ff0030303f0ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccccf33300cc300e0f038cc330cfc8c3fd33ff4c0fd3ff3000f1333f43ff2
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 718709377
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0f103f70fd3333ccc00c0c3030300f1
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f30c3b30e003b00e3038f0e
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 718709477
noncomputable def c2139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033303bc0e3fc83f2cfcbff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2139t⟩
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  decide +kernel
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 3278869217
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf230cbc3233f40fdc3f7cfd00f40f1c3c403100c0c30f0c4c3d
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cfff3b3ce3f3b033c338c0e0338ff20fcb3f2ffc83ce
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 4558869217
noncomputable def c2141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f2c3c40fd00c0c3003c70fd
noncomputable def c2141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00cf033033f3ce0038c0e0f38fce
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2141t⟩
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  decide +kernel
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 5838869217
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f2c3c40fd00c0c3003c70fd
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cc00f033cfce30383cecf38033
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 9678869217
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8cfdf3f40fdc3c7c3dc3f7f31ccc4f31f0c403030c0c310cc40f1
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00f033ffcecf38fcec0cfcce3038cce3fcbcf20fcb3f2ffc83ce
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 10958869217
noncomputable def c2144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbcfdc3f4cfd0cc8cf1f3c40f100c0c30c3c40fd
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33ffcecf38fcec0ccc0ef038ff20fcb3f2ffc83ce
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2144t⟩
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 16078869217
noncomputable def c2145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320fc8cfd03f70fdf3f40f1c3c4c3100c0c30f0c4c3d
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff0333f3bfce00ff0ce0f38c0e3fcbff2033b3ce
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2145t⟩
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 17358869217
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f4cfdf3f70f100c0c3003c40fd
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303ff3ce3fc8c0e0f38fce
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 18638869217
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff033f0ccc3fcf38fceffc8c0e0f3bfce
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 21198869217
noncomputable def c2148tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c2148tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7ff10fc73f13fc40fd
noncomputable def c2148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2148tll c2148tlr
noncomputable def c2148trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cceffc8c0e333b3f23ff7ffd0fc8ff2
noncomputable def c2148trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff033cf38fceff3b03f
noncomputable def c2148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2148trl c2148trr
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2148t⟩
theorem c2148tll_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tll.values = true := by
  decide +kernel
theorem c2148tlr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tlr.values = true := by
  decide +kernel
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2148tll c2148tlr (by decide +kernel) c2148tll_closed c2148tlr_closed
theorem c2148trl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148trl.values = true := by
  decide +kernel
theorem c2148trr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148trr.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2148trl c2148trr (by decide +kernel) c2148trl_closed c2148trr_closed
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 22478869217
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233f7cfd03f4ff1ffc70fd0fc4cf1f3c40f100c0c30c3c73f1
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0ccfceff3b03f0f38ccef338c0e3fcbff2f03b3ce
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 1999029217
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff33b0333038ff2ffc8cce0fc80fdc3f40f100c0c30c3c73f2
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 3279029217
noncomputable def c2151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203f70fd30c80f100c0c3000c70f1
noncomputable def c2151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0ccc0ecfc8ff2ffc8cce
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2151t⟩
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tl.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tr.values = true := by
  decide +kernel
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 4559029217
noncomputable def c2152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3f403230cb0f100c0c3003c40fd
noncomputable def c2152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0ccc0ecfc8ff2ffc8cce
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2152t⟩
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  decide +kernel
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 5839029217
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c033c0cccceffc8c0ef33b3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 9679029217
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c40fdc3f7c3100c0c3030c40f1
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0ccc0ecfc8ff2ffc8cce
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 10959029217
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0fd30cb0f100c0c3003c40fd
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0ccc0ecfc8ff2ffc8cce
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 12239029217
noncomputable def c2156tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ff003c70f133c3cf000c0c30f0c0ff0
noncomputable def c2156tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fff43f2cfcb3fd33f7cfd0ff4ffd
noncomputable def c2156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2156tll c2156tlr
noncomputable def c2156trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333f3bfcec0cc3ce3038ccef33b3ce
noncomputable def c2156trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3ff330ccf3333ccf00f
noncomputable def c2156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2156trl c2156trr
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2156t⟩
theorem c2156tll_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tll.values = true := by
  decide +kernel
theorem c2156tlr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tlr.values = true := by
  decide +kernel
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2156tll c2156tlr (by decide +kernel) c2156tll_closed c2156tlr_closed
theorem c2156trl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156trl.values = true := by
  decide +kernel
theorem c2156trr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156trr.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2156trl c2156trr (by decide +kernel) c2156trl_closed c2156trr_closed
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 14799029217
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff33b0333038ff2ffc8cce0fc80fdc3f40f100c0c30c3c73f2
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 16079029217
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80fdc3f40f100c0c3030c70f1
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0ccc0ecfc8ff2ffc8cce
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 17359029217
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0fd30cb0f100c0c3003c40fd
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0ccc0ecfc8ff2ffc8cce
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 18639029217
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f233f7cfdcfcb0f103f7c3000c0c3003c70fd
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03f30cfc3330fcfceff383ce333bccecf3b033
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 21199029217
noncomputable def c2161tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c2161tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c2161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2161tll c2161tlr
noncomputable def c2161trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3038ccef338ff2fff43f2cfcbff2
noncomputable def c2161trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f3bfcec0cc0ff
noncomputable def c2161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2161trl c2161trr
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2161t⟩
theorem c2161tll_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tll.values = true := by
  decide +kernel
theorem c2161tlr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tlr.values = true := by
  decide +kernel
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2161tll c2161tlr (by decide +kernel) c2161tll_closed c2161tlr_closed
theorem c2161trl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161trl.values = true := by
  decide +kernel
theorem c2161trr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161trr.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2161trl c2161trr (by decide +kernel) c2161trl_closed c2161trr_closed
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 22479029217
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3c40fdc3f70f100c0c3003c4cf1
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0cfc0e3fcbff23038cce
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 23759029217
noncomputable def c2163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f4cf2f3cb0f100c0c3003c40fd
noncomputable def c2163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0cfc0e3fcbff23038cce
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2163t⟩
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  decide +kernel
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 3279189217
noncomputable def c2164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70f100f703100c0c30f0c00f1
noncomputable def c2164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb0f233c8c32c3f4cfdf3f40f2
noncomputable def c2164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2164tll c2164tlr
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fc0ff0ccc0f033ffcecf38fce303b3f23fcbff20f3b033
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2164t⟩
theorem c2164tll_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tll.values = true := by
  decide +kernel
theorem c2164tlr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tlr.values = true := by
  decide +kernel
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2164tll c2164tlr (by decide +kernel) c2164tll_closed c2164tlr_closed
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 4559189217
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f033333cc0effcb00e00cf3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 5839189217
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c033ffc8c0ec0cf3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 16079189217
noncomputable def c2167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f70f130f4c3100c0c30f0c00f1
noncomputable def c2167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbc32c3f4cfdf3f43f2
noncomputable def c2167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2167tll c2167tlr
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33ff03ff0cc03f03fffcecf38fcef3380cec338cce0f3b033
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2167t⟩
theorem c2167tll_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tll.values = true := by
  decide +kernel
theorem c2167tlr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tlr.values = true := by
  decide +kernel
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2167tll c2167tlr (by decide +kernel) c2167tll_closed c2167tlr_closed
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 17359189217
noncomputable def c2168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc0cccff3038ff2ffcbc0e0fc80fdc3f40f100c0c30c3c73f2
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2168t⟩
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  decide +kernel
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 18639189217
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f233f7cfdcfcb0f103f7c3000c0c3003c70fd
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fc0ffc3ff033f0ccfce0f3b3ceff38c3f
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 22479189217
noncomputable def c2170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70f100c0c3003c4cf1
noncomputable def c2170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fff43f2cfcb3fd03f70fd0ff4ffd
noncomputable def c2170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2170tll c2170tlr
noncomputable def c2170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf38fceff3bcce303bc0e33383ce
noncomputable def c2170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c2170trl c2170trr
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2170t⟩
theorem c2170tll_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tll.values = true := by
  decide +kernel
theorem c2170tlr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tlr.values = true := by
  decide +kernel
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2170tll c2170tlr (by decide +kernel) c2170tll_closed c2170tlr_closed
theorem c2170trl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170trl.values = true := by
  decide +kernel
theorem c2170trr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170trr.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c2170trl c2170trr (by decide +kernel) c2170trl_closed c2170trr_closed
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 719509237
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e300cc00f1303f433f20033003cc000c33030000300fcc
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 719509357
noncomputable def c2172t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cc33f20ffc8300e03cc400f1000c3303003f30c0fd
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2172t⟩
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172t.values = true := by
  decide +kernel
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 3279669217
noncomputable def c2173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c0c3000c70f1
noncomputable def c2173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbffd30cb3fd03f70fd0ff4ffd
noncomputable def c2173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2173tll c2173tlr
noncomputable def c2173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef33bff20fcb3f23fc8c0e
noncomputable def c2173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f3f3bfcec0cc0cf
noncomputable def c2173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2173trl c2173trr
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2173t⟩
theorem c2173tll_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tll.values = true := by
  decide +kernel
theorem c2173tlr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tlr.values = true := by
  decide +kernel
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2173tll c2173tlr (by decide +kernel) c2173tll_closed c2173tlr_closed
theorem c2173trl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173trl.values = true := by
  decide +kernel
theorem c2173trr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173trr.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2173trl c2173trr (by decide +kernel) c2173trl_closed c2173trr_closed
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 4559669217
noncomputable def c2174tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c2174tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcbffd0ff73fd3ff4032
noncomputable def c2174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2174tll c2174tlr
noncomputable def c2174trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383cecf38cce0038c0e033bcce
noncomputable def c2174trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f00cf033003c0cf
noncomputable def c2174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2174trl c2174trr
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2174t⟩
theorem c2174tll_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tll.values = true := by
  decide +kernel
theorem c2174tlr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tlr.values = true := by
  decide +kernel
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2174tll c2174tlr (by decide +kernel) c2174tll_closed c2174tlr_closed
theorem c2174trl_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174trl.values = true := by
  decide +kernel
theorem c2174trr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174trr.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2174trl c2174trr (by decide +kernel) c2174trl_closed c2174trr_closed
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 5839669217
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbffd0fcb3fdc3f43fd3ff7ff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00fc0cc00f033ffcecf38fcef33bff23038cce0f38033
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 8399669217
noncomputable def c2176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8c0fd033f40ffd0fcc000f1000c330300ccc00ff1
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033ccccf30f3c3fce03fc8300e0cf38c033
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2176t⟩
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tl.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 2) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 9679669217
noncomputable def c2177tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f0c433100c0c3030c7331
noncomputable def c2177tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdcfc4ff1ffc4cfd
noncomputable def c2177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2177tll c2177tlr
noncomputable def c2177trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bff23038cce0fcb3f2f0c8cf2f3c8ff2
noncomputable def c2177trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f033cf38fceff3b00f
noncomputable def c2177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2177trl c2177trr
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2177t⟩
theorem c2177tll_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tll.values = true := by
  decide +kernel
theorem c2177tlr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tlr.values = true := by
  decide +kernel
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2177tll c2177tlr (by decide +kernel) c2177tll_closed c2177tlr_closed
theorem c2177trl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177trl.values = true := by
  decide +kernel
theorem c2177trr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177trr.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2177trl c2177trr (by decide +kernel) c2177trl_closed c2177trr_closed
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 10959669217
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc80ffd0ccc83f3203fc4c0fd000c33030003c40cfd
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033ccccf30f3c3fce03fc8300e0cf38c033
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 2) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 12239669217
noncomputable def c2179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7ff003c70f133c3cf000c0c30f0c0ff0
noncomputable def c2179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb3fd3ff7ffd33f7cfdffc40fdc3f43fd
noncomputable def c2179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2179tll c2179tlr
noncomputable def c2179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3ce3f3bfce333bcce3fcbff230383ce
noncomputable def c2179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3ccff33f0cc333cccf00f
noncomputable def c2179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2179trl c2179trr
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2179t⟩
theorem c2179tll_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tll.values = true := by
  decide +kernel
theorem c2179tlr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tlr.values = true := by
  decide +kernel
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2179tll c2179tlr (by decide +kernel) c2179tll_closed c2179tlr_closed
theorem c2179trl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179trl.values = true := by
  decide +kernel
theorem c2179trr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179trr.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2179trl c2179trr (by decide +kernel) c2179trl_closed c2179trr_closed
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 16079669217
noncomputable def c2180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c0c3030c70f1
noncomputable def c2180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c2180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2180tll c2180tlr
noncomputable def c2180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cec338ccef338c0ecfc8ff2ffc80ce
noncomputable def c2180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfcec0cf03f
noncomputable def c2180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2180trl c2180trr
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2180t⟩
theorem c2180tll_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tll.values = true := by
  decide +kernel
theorem c2180tlr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tlr.values = true := by
  decide +kernel
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2180tll c2180tlr (by decide +kernel) c2180tll_closed c2180tlr_closed
theorem c2180trl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180trl.values = true := by
  decide +kernel
theorem c2180trr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180trr.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2180trl c2180trr (by decide +kernel) c2180trl_closed c2180trr_closed
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 17359669217
noncomputable def c2181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcbffd30cb3fdc3f43fd3ff7ff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fffcec0cc0ffcf3bcce0f38c0e3fcbff23338fce
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2181t⟩
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 18639669217
noncomputable def c2182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f100c0c30f0c03f1
noncomputable def c2182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c2182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2182tll c2182tlr
noncomputable def c2182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03330cfc33cf38fce333bcce0f3bfce
noncomputable def c2182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c2182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2182trl c2182trr
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2182t⟩
theorem c2182tll_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tll.values = true := by
  decide +kernel
theorem c2182tlr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tlr.values = true := by
  decide +kernel
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2182tll c2182tlr (by decide +kernel) c2182tll_closed c2182tlr_closed
theorem c2182trl_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182trl.values = true := by
  decide +kernel
theorem c2182trr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182trr.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2182trl c2182trr (by decide +kernel) c2182trl_closed c2182trr_closed
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 21199669217
noncomputable def c2183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c2183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c2183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2183tll c2183tlr
noncomputable def c2183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3038ccef338ff2fff43f2cfcbff2
noncomputable def c2183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f3bfcec0cc0ff
noncomputable def c2183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2183trl c2183trr
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2183t⟩
theorem c2183tll_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tll.values = true := by
  decide +kernel
theorem c2183tlr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tlr.values = true := by
  decide +kernel
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2183tll c2183tlr (by decide +kernel) c2183tll_closed c2183tlr_closed
theorem c2183trl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183trl.values = true := by
  decide +kernel
theorem c2183trr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183trr.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2183trl c2183trr (by decide +kernel) c2183trl_closed c2183trr_closed
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 22479669217
noncomputable def c2184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f100c0c3003c4cf1
noncomputable def c2184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ffdfff43fdffc40fdc3f73fd
noncomputable def c2184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2184tll c2184tlr
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fff3b03303ff3cef3383cef038ff2ffc8c0e3338fce
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2184t⟩
theorem c2184tll_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tll.values = true := by
  decide +kernel
theorem c2184tlr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tlr.values = true := by
  decide +kernel
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2184tll c2184tlr (by decide +kernel) c2184tll_closed c2184tlr_closed
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 23759669217
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cbffd33cb3fdc3f43fd3ff7ff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fff3b03303ff3cef3383ce303b3f23fcbff23338fce
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 3279829217
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203f70fd0ff70f100c0c3003c403d
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf3b033033cc0e0fcb3f23fc83ce
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 4559829217
noncomputable def c2187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc803203cb0f2c3c40fd00c0c3003c70fd
noncomputable def c2187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f033003c0cf0f3b3ce0038c0e0338033
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2187t⟩
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tl.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tr.values = true := by
  decide +kernel
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 5839829217
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0fd0fcb0f100c0c3003c40fd
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03330383cecf3b033
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 16079829217
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f2c3f4cfd3ff70f130f4c3100c0c3003c40fd
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ffc0cc03fc0fccce0f380ce3fc8c0ec33b3ce
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 17359829217
noncomputable def c2190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380ce0fcb3f23fc80fdc3f40f100c0c30c3c4c32
noncomputable def c2190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3f3b03333383cecf3803f
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2190t⟩
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tl.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tr.values = true := by
  decide +kernel
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 18639829217
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ceffc8c0ecfcbcfd0fc8ff2c3f70f103f7c3000c0c3003c4cfd
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0ff0333f3bfcef0cf0ff
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 21199829217
noncomputable def c2192tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c2192tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c2192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2192tll c2192tlr
noncomputable def c2192trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3038ccef338ff2fff43f2cfcbff2
noncomputable def c2192trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f3bfcec0cc0ff
noncomputable def c2192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2192trl c2192trr
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2192t⟩
theorem c2192tll_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tll.values = true := by
  decide +kernel
theorem c2192tlr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tlr.values = true := by
  decide +kernel
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2192tll c2192tlr (by decide +kernel) c2192tll_closed c2192tlr_closed
theorem c2192trl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192trl.values = true := by
  decide +kernel
theorem c2192trr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192trr.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2192trl c2192trr (by decide +kernel) c2192trl_closed c2192trr_closed
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 22479829217
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f203f4ff1ffc70fd0fc4cf1f3c40f100c0c30c3c73f1
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff033c0ff0ff3f383cecf38cce303bc0ef33bfce
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 9679989217
noncomputable def c2194t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c3ff20c038c033003c4c0fd000c3303003cc433f2
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2194t⟩
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194t.values = true := by
  decide +kernel
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 16079989217
noncomputable def c2195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fdc03c4303d3c0f73031000c330300c0c400f1
noncomputable def c2195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0338300e0033833f20cff733fd3c0cb33f2
noncomputable def c2195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2195tll c2195tlr
noncomputable def c2195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfce300cc0fcecc33803cec0f3b0fce
noncomputable def c2195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3ffc03ff003fc30ffcc3ff03ff
noncomputable def c2195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c2195trl c2195trr
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2195t⟩
theorem c2195tll_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tll.values = true := by
  decide +kernel
theorem c2195tlr_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tlr.values = true := by
  decide +kernel
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2195tll c2195tlr (by decide +kernel) c2195tll_closed c2195tlr_closed
theorem c2195trl_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195trl.values = true := by
  decide +kernel
theorem c2195trr_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195trr.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c2195trl c2195trr (by decide +kernel) c2195trl_closed c2195trr_closed
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 17359989217
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff300cc33ceccf38c0ff0c03833f2ccfc800f1000c33030303f7300e
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 18639989217
noncomputable def c2197tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f2f03f4f0fdfc3f400f1000c33030fc0c0c0fd
noncomputable def c2197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300ccf3cefcf3833ce3cfcbf3f20c03b33ce
noncomputable def c2197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2197tll c2197tlr
noncomputable def c2197trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ff3c3fff0ff0cffcc0fffc0cf303ffc0ffc0ff
noncomputable def c2197trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3ffffcffffcffc0fff33ffc3fff
noncomputable def c2197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62463) c2197trl c2197trr
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2197t⟩
theorem c2197tll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tll.values = true := by
  decide +kernel
theorem c2197tlr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlr.values = true := by
  decide +kernel
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2197tll c2197tlr (by decide +kernel) c2197tll_closed c2197tlr_closed
theorem c2197trl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trl.values = true := by
  decide +kernel
theorem c2197trr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197trr.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62463) c2197trl c2197trr (by decide +kernel) c2197trl_closed c2197trr_closed
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 22479989217
noncomputable def c2198tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xb7de633bb9000a800003d9dbdefc00003d9d00005de633bb9000000000328100000000001800150700000180bdf8700000180000001ef31281
noncomputable def c2198tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2def70000bbf1bdef71ef316dd016f70000bbf1016f71ef316dd2def7de633bb9bdef7de633bb9000b71ef316dd2def71ef316dd
noncomputable def c2198tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25253843778489) c2198tlll c2198tllr
noncomputable def c2198tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x16f71ef3fbf12def700f75bf1bdef700f75bf1000b71ef3fbf10000500f75bf1000b700073bf12def700073bf1bdef700073bf1016f700f75bf1
noncomputable def c2198tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xbdef700003e4e0000500f79e46016f700003e4e2def700000e2ebdef71ef3fbf1000050000040e000050007bca2bdef700000e2e
noncomputable def c2198tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 808102911015921) c2198tlrl c2198tlrr
noncomputable def c2198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3341377182153713) c2198tll c2198tlr
noncomputable def c2198trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x16f7de62d75ebdef70007be5600005de62d75e000b7de62d75e000b70007be56016f71ef31e4e2def71ef31e4ebdef71ef31e4e2def70007be56
noncomputable def c2198trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xbdefc00000383bdef700f79e7e000a800000383016f700f79e7ebdef7de62d75e2def70007bcf2bdef70007bcf22def700f79e7e
noncomputable def c2198trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 808106122729310) c2198trll c2198trlr
noncomputable def c2198trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2defc00f79fc7bdeee1ef319b7016fc00f79fc7016ee1ef319b7bdefc0000058f0000000f79897000ae1ef319b72deee1ef319b7
noncomputable def c2198trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xbdefc000039efbdefc0007bae7016fc000039ef000bc0007bae7016f700f798df2def700f798dfbdef700f798df2defc0007bae7
noncomputable def c2198trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3341398673170375) c2198trrl c2198trrr
noncomputable def c2198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 808123866547599) c2198trl c2198trr
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 786498264654) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x7b00f791ef310000300000), (unpackWindows 8 4 5 0xbdefcbdef72def7016f7000b7000a80000500000), c2198t⟩
theorem c2198tlll_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198tlll.values = true := by
  decide +kernel
theorem c2198tllr_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198tllr.values = true := by
  decide +kernel
theorem c2198tll_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25253843778489) c2198tlll c2198tllr (by decide +kernel) c2198tlll_closed c2198tllr_closed
theorem c2198tlrl_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198tlrl.values = true := by
  decide +kernel
theorem c2198tlrr_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198tlrr.values = true := by
  decide +kernel
theorem c2198tlr_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 808102911015921) c2198tlrl c2198tlrr (by decide +kernel) c2198tlrl_closed c2198tlrr_closed
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3341377182153713) c2198tll c2198tlr (by decide +kernel) c2198tll_closed c2198tlr_closed
theorem c2198trll_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198trll.values = true := by
  decide +kernel
theorem c2198trlr_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198trlr.values = true := by
  decide +kernel
theorem c2198trl_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 808106122729310) c2198trll c2198trlr (by decide +kernel) c2198trll_closed c2198trlr_closed
theorem c2198trrl_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198trrl.values = true := by
  decide +kernel
theorem c2198trrr_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198trrr.values = true := by
  decide +kernel
theorem c2198trr_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3341398673170375) c2198trrl c2198trrr (by decide +kernel) c2198trrl_closed c2198trrr_closed
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 808123866547599) c2198trl c2198trr (by decide +kernel) c2198trl_closed c2198trr_closed
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 3) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 786498264654) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 716957237
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c0cf0fd30383f3c3c7ccc03c700c00c0c3033300fd
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 717117257
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c703d03c70f133c4cccf330c3000c3030f033031
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f3f03b033c3f4c023038cf3
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 717277257
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703d3333ccc00c0c30f033031
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf33008c0ec0cfcf3
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 717437257
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c703d3333ccc00c0c30f033031
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3c008c02303bcf3
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 717597257
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703d3333ccc00c0c30f033031
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf33008c0ec0cfcf3
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 717917257
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7ccc00c7031c033c0c00c0c300030ccc
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f3303b03303f70fd3008cf3
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 718077257
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fd03c70f100f4cccf330c0c00c0c30f033031
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f33008c0ec0cccf3
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 718237257
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c703d3333ccc00c0c30f033031
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f300cf033003b00e3038cf3
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 718877257
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f7c3103c70f13333ccc00c0c30f033031
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf330cbc32303bcf3
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 719037257
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703d3333ccc00c0c30f033031
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf330cbc32303bcf3
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 719517257
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f40f1f333031c3c40ccc330c0c00c0c30f030ccc
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcc0f3c3ccc0ec3f4c32c0cccf3
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 719677257
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703d3333ccc00c0c30f033031
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330c8c0ec0cfcf3
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 716957277
noncomputable def c2211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03330380330fcf0fdc3c40fdf33003030c0ccc03c700e
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2211t⟩
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  decide +kernel
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 716957337
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c330fccc0cc333ff0030303f0ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff330cccc033330cccf330c038c3fd33ff4c0fd3ff3000f1333f43c0e
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 4556957357
noncomputable def c2213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c2213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dc0f4c3d0cf70f13f33fcc03c403d
noncomputable def c2213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2213tll c2213tlr
noncomputable def c2213trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc30e3c38033cff400e03f70fd0ff4c0e
noncomputable def c2213trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcfccff3033ccf3cccc0f3c3cc3f3
noncomputable def c2213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2213trl c2213trr
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2213t⟩
theorem c2213tll_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tll.values = true := by
  decide +kernel
theorem c2213tlr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tlr.values = true := by
  decide +kernel
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2213tll c2213tlr (by decide +kernel) c2213tll_closed c2213tlr_closed
theorem c2213trl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213trl.values = true := by
  decide +kernel
theorem c2213trr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213trr.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2213trl c2213trr (by decide +kernel) c2213trl_closed c2213trr_closed
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 8396957357
noncomputable def c2214tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf030fc0ccc03333f0cffc0f00ccc3c33330cfcc33c30000c3303000cc33cf0
noncomputable def c2214tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c4c03d3ff30f3cccff3000f13f330f0cccf330ff0c3cc333f0ccc33333cc
noncomputable def c2214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c2214tll c2214tlr
noncomputable def c2214trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc383f0e0c038c3fd33ff43c0e303f4cf3d0fcf4c33d330f43c3d0ccf4ccfd
noncomputable def c2214trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0333ccff330fcc33f30ffcc30f3333cccf33330ccc333303cc3cf3
noncomputable def c2214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2214trl c2214trr
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2214t⟩
theorem c2214tll_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tll.values = true := by
  decide +kernel
theorem c2214tlr_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tlr.values = true := by
  decide +kernel
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c2214tll c2214tlr (by decide +kernel) c2214tll_closed c2214tlr_closed
theorem c2214trl_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214trl.values = true := by
  decide +kernel
theorem c2214trr_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214trr.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2214trl c2214trr (by decide +kernel) c2214trl_closed c2214trr_closed
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 2) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 17356957357
noncomputable def c2215tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c30cf000c0c303cc0ff0
noncomputable def c2215tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403dc0f40f1f330fccff330f1
noncomputable def c2215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2215tll c2215tlr
noncomputable def c2215trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff4c0e3c3b0fdccf4f3d03f43fd
noncomputable def c2215trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcff303fc3f303cf0f333cf3f3
noncomputable def c2215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2215trl c2215trr
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2215t⟩
theorem c2215tll_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tll.values = true := by
  decide +kernel
theorem c2215tlr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tlr.values = true := by
  decide +kernel
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2215tll c2215tlr (by decide +kernel) c2215tll_closed c2215tlr_closed
theorem c2215trl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215trl.values = true := by
  decide +kernel
theorem c2215trr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215trr.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2215trl c2215trr (by decide +kernel) c2215trl_closed c2215trr_closed
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 21196957357
noncomputable def c2216tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff00c03333f000fc033f00ffc33f30cc3c33c30000c33030cccc33cf0
noncomputable def c2216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf40c3d3ff3000f103fc433cc3cf30f0cc0cc303f0c3f3303fcc
noncomputable def c2216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c2216tll c2216tlr
noncomputable def c2216trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff38c0330c0383c0e0cf38c3fd03ff4c0fd03cf43f3d333f4cffd
noncomputable def c2216trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff303fc0cff333fc33f303fcc00f330ccccf33033cc3ff3
noncomputable def c2216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c2216trl c2216trr
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2216t⟩
theorem c2216tll_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tll.values = true := by
  decide +kernel
theorem c2216tlr_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tlr.values = true := by
  decide +kernel
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c2216tll c2216tlr (by decide +kernel) c2216tll_closed c2216tlr_closed
theorem c2216trl_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216trl.values = true := by
  decide +kernel
theorem c2216trr_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216trr.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c2216trl c2216trr (by decide +kernel) c2216trl_closed c2216trr_closed
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 716957377
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b0f103f70fd3333ccc00c0c3030300f1
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf0f30fcf3f300cf0330c3b30e3c380f3
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 3276957397
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c30fcc3f3f3c0cc3f33fcf0fdc3c40fdf33003030c0ccc03c4c0e
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 16076957397
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cf1f3c40fdf3300f100c0c3033330f1
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fcfccff3f03b0330fcfff3
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 10956957437
noncomputable def c2220tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fc0c3f330fc3c3f0f03c000c33030fc0c3f03c
noncomputable def c2220tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c38300e03c38f0fdc03c4c0fdf03f7f0fd
noncomputable def c2220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2220tll c2220tlr
noncomputable def c2220trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3300cc03f3c0fccff0ef3c383f0ecfc3bff0e
noncomputable def c2220trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3ff3f30cfcf33f33cfcc33cf
noncomputable def c2220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c2220trl c2220trr
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2220t⟩
theorem c2220tll_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tll.values = true := by
  decide +kernel
theorem c2220tlr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tlr.values = true := by
  decide +kernel
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2220tll c2220tlr (by decide +kernel) c2220tll_closed c2220tlr_closed
theorem c2220trl_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220trl.values = true := by
  decide +kernel
theorem c2220trr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220trr.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c2220trl c2220trr (by decide +kernel) c2220trl_closed c2220trr_closed
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 4556957457
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c7c3d03f7cfc00c0c3033f00f1
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333c3f33038033c0cf3f3
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
