import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3720M : Machine 4 := unpackMachine4 15277341217
noncomputable def c3720tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b183b41ec40000ed051501583b41ec4000000328100000000600b3a800018064ea00006000005a0a281
noncomputable def c3720tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6326000ed55ec6007684d0166000ed54ac6007684d7b183b41ec58f60ed07b1000a01da1358c6007684d
noncomputable def c3720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702433195953) c3720tll c3720tlr
noncomputable def c3720trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15801d9909ec600079a6000a3b418a8ac600079a663180001239ec6000048e000a001e6998c600079a6
noncomputable def c3720trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x63260002a7d8c4800038301660002a7d8f6000365a631e01d9909ec780766422b18000d9680548000383
noncomputable def c3720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740748125762) c3720trl c3720trr
noncomputable def c3720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c3720tl c3720tr
noncomputable def c3720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b400018000), (unpackWindows 12 3 5 0x632602cdec7b18f2b1ec7b1ec6318c2b1802b00028000), c3720t⟩
theorem c3720tll_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720tll.values = true := by
  decide +kernel
theorem c3720tlr_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720tlr.values = true := by
  decide +kernel
theorem c3720tl_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702433195953) c3720tll c3720tlr (by decide +kernel) c3720tll_closed c3720tlr_closed
theorem c3720trl_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720trl.values = true := by
  decide +kernel
theorem c3720trr_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720trr.values = true := by
  decide +kernel
theorem c3720tr_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740748125762) c3720trl c3720trr (by decide +kernel) c3720trl_closed c3720trr_closed
theorem c3720t_closed : every (GhostNGram.checkLocal c3720M c3720S 2) c3720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c3720tl c3720tr (by decide +kernel) c3720tl_closed c3720tr_closed
noncomputable def c3720 : VerifiedNonhalting4 := ⟨c3720M,
  GhostNGram.check_neverHalts c3720M c3720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3720t_closed)⟩
noncomputable def c3721M : Machine 4 := unpackMachine4 15278141217
noncomputable def c3721tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0ff3c0f3f0fc3c3ff303c3c0fcf0fccc3fc303ccc3f030000c0f0303f0c0ff30
noncomputable def c3721tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33433cd3c3343f0d0c3343ccd0cc340c0d00c340c31fffc00031003c40f0d
noncomputable def c3721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c3721tll c3721tlr
noncomputable def c3721trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3033033f83cfe003f80c3e0f0f830fe000f833020fc0830020ff34ffcd0f008303e
noncomputable def c3721trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfc3c3f3f0fcf33f0c0fc3f333fccc33330f0ccfc333ccccf03f
noncomputable def c3721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c3721trl c3721trr
noncomputable def c3721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c3721tl c3721tr
noncomputable def c3721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3721t⟩
theorem c3721tll_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721tll.values = true := by
  decide +kernel
theorem c3721tlr_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721tlr.values = true := by
  decide +kernel
theorem c3721tl_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c3721tll c3721tlr (by decide +kernel) c3721tll_closed c3721tlr_closed
theorem c3721trl_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721trl.values = true := by
  decide +kernel
theorem c3721trr_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721trr.values = true := by
  decide +kernel
theorem c3721tr_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c3721trl c3721trr (by decide +kernel) c3721trl_closed c3721trr_closed
theorem c3721t_closed : every (GhostNGram.checkLocal c3721M c3721S 2) c3721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c3721tl c3721tr (by decide +kernel) c3721tl_closed c3721tr_closed
noncomputable def c3721 : VerifiedNonhalting4 := ⟨c3721M,
  GhostNGram.check_neverHalts c3721M c3721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3721t_closed)⟩
noncomputable def c3722M : Machine 4 := unpackMachine4 15278621217
noncomputable def c3722tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c3722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330d03c3400f103034030dfffc000313cfc3f3f03ffc00c31
noncomputable def c3722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c3722tll c3722tlr
noncomputable def c3722trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc83f323ff3430320f0c833cd3cf343ccd0c334f0cd3f3343fcd
noncomputable def c3722trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfcff333c0fcfc3f3c0ccfc330f0f830fe0f3f8f333
noncomputable def c3722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c3722trl c3722trr
noncomputable def c3722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c3722tl c3722tr
noncomputable def c3722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3722t⟩
theorem c3722tll_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tll.values = true := by
  decide +kernel
theorem c3722tlr_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tlr.values = true := by
  decide +kernel
theorem c3722tl_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c3722tll c3722tlr (by decide +kernel) c3722tll_closed c3722tlr_closed
theorem c3722trl_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722trl.values = true := by
  decide +kernel
theorem c3722trr_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722trr.values = true := by
  decide +kernel
theorem c3722tr_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c3722trl c3722trr (by decide +kernel) c3722trl_closed c3722trr_closed
theorem c3722t_closed : every (GhostNGram.checkLocal c3722M c3722S 2) c3722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c3722tl c3722tr (by decide +kernel) c3722tl_closed c3722tr_closed
noncomputable def c3722 : VerifiedNonhalting4 := ⟨c3722M,
  GhostNGram.check_neverHalts c3722M c3722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3722t_closed)⟩
noncomputable def c3723M : Machine 4 := unpackMachine4 15278781217
noncomputable def c3723tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x51d471500003e59c540003a8e2810001cb38a06719800050d994e0000a06719800028100000000600b9d8000180394e0000a040000003281
noncomputable def c3723tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ce2ea3a934b38aa8ea4d8ce2aa3a934002ba8ea4d2ce2002a936338800aa4d9c660551d14059d1d47459c674751d14002aa8ea4d
noncomputable def c3723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24026367813) c3723tll c3723tlr
noncomputable def c3723trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23328000382000a0001a38002807cb650172000f9b4a7280003820166ea3a346719ba8e8d19c66002a344059aa8e8d19c66aa3a344059807c8d9
noncomputable def c3723trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x172000369c0028f969ba2ce2000e7c80568000483000b47526e8b38d1d49ba000a00272d8b3881549ba8ce205526ea338d1d49ba
noncomputable def c3723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420348291498) c3723trl c3723trr
noncomputable def c3723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420409690701) c3723tl c3723tr
noncomputable def c3723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x7c1f2d47500aa3a8e551c00280018000), (unpackWindows 11 3 5 0x2e671980b38ce259c66539ca78cca53940028000), c3723t⟩
theorem c3723tll_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723tll.values = true := by
  decide +kernel
theorem c3723tlr_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723tlr.values = true := by
  decide +kernel
theorem c3723tl_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24026367813) c3723tll c3723tlr (by decide +kernel) c3723tll_closed c3723tlr_closed
theorem c3723trl_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723trl.values = true := by
  decide +kernel
theorem c3723trr_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723trr.values = true := by
  decide +kernel
theorem c3723tr_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420348291498) c3723trl c3723trr (by decide +kernel) c3723trl_closed c3723trr_closed
theorem c3723t_closed : every (GhostNGram.checkLocal c3723M c3723S 2) c3723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420409690701) c3723tl c3723tr (by decide +kernel) c3723tl_closed c3723tr_closed
noncomputable def c3723 : VerifiedNonhalting4 := ⟨c3723M,
  GhostNGram.check_neverHalts c3723M c3723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3723t_closed)⟩
noncomputable def c3724M : Machine 4 := unpackMachine4 15278941217
noncomputable def c3724tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b5ae739cd4002c1ce735015ae739cd40000ed0515000ae739cd4ad6b9ce7350000e73945400039ca28100016828a05b3a800018000000000600b3a80001800000000ca0400041ce515
noncomputable def c3724tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad6807684d0166000ed54002807684d2b5a3b41cd5ad68ed07352b5a01da134ad6da0e7356b5b6839cd4002da0e7352b5b0739cd5ad6c1ce735015b6839cd40568ed0735
noncomputable def c3724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23288670005) c3724tll c3724tlr
noncomputable def c3724trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56c1ce6ba2b5b0739ae8ad6b9ce6ba000a3b41aa8056b9ce6ba6b5ae739ae9ad680079a6000ae739aa800280079a6000a0001239ad6800048e2b5a001e698002c1ce6aa
noncomputable def c3724trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x598000a9f6b660002a7c05480003832b5a000db69ad680036da6b520000e0dad68ed06ba015a01d9b09ad6da0e6ba015b6839ae8ad6da0e6ba2b5a3b41ae9ad680766c2
noncomputable def c3724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844354803386) c3724trl c3724trr
noncomputable def c3724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1845091122005) c3724tl c3724tr
noncomputable def c3724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d87685a0e839ce7380018000), (unpackWindows 7 3 5 0xd6cc059b5ad2b5a02b40028000), c3724t⟩
theorem c3724tll_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724tll.values = true := by
  decide +kernel
theorem c3724tlr_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724tlr.values = true := by
  decide +kernel
theorem c3724tl_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23288670005) c3724tll c3724tlr (by decide +kernel) c3724tll_closed c3724tlr_closed
theorem c3724trl_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724trl.values = true := by
  decide +kernel
theorem c3724trr_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724trr.values = true := by
  decide +kernel
theorem c3724tr_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844354803386) c3724trl c3724trr (by decide +kernel) c3724trl_closed c3724trr_closed
theorem c3724t_closed : every (GhostNGram.checkLocal c3724M c3724S 2) c3724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1845091122005) c3724tl c3724tr (by decide +kernel) c3724tl_closed c3724tr_closed
noncomputable def c3724 : VerifiedNonhalting4 := ⟨c3724M,
  GhostNGram.check_neverHalts c3724M c3724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3724t_closed)⟩
noncomputable def c3725M : Machine 4 := unpackMachine4 15279101217
noncomputable def c3725tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3343f0d3c3340c0d000c400f10cc37f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c3725tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f3f0fcf33f3fcccfc333ccccf03f0f3f83c3e0c3f83c323ff3430320c0f8f033
noncomputable def c3725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c3725tl c3725tr
noncomputable def c3725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3725t⟩
theorem c3725tl_closed : every (GhostNGram.checkLocal c3725M c3725S 2) c3725tl.values = true := by
  decide +kernel
theorem c3725tr_closed : every (GhostNGram.checkLocal c3725M c3725S 2) c3725tr.values = true := by
  decide +kernel
theorem c3725t_closed : every (GhostNGram.checkLocal c3725M c3725S 2) c3725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c3725tl c3725tr (by decide +kernel) c3725tl_closed c3725tr_closed
noncomputable def c3725 : VerifiedNonhalting4 := ⟨c3725M,
  GhostNGram.check_neverHalts c3725M c3725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3725t_closed)⟩
noncomputable def c3726M : Machine 4 := unpackMachine4 15279741217
noncomputable def c3726tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0f0f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c3726tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd3c3340f0d00c34330d0fc340c31003c7fff0fcfc0fff0000c40c0d
noncomputable def c3726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c3726tll c3726tlr
noncomputable def c3726trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe0c3f8303e0ccc83f320f0f8ffcd0c0c8f3cd3f33433cd0ff343c32
noncomputable def c3726trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f3fcfc333f0f0fcfc3f3ccfcff330c0fcfc330f3f8f0333ccccf03f
noncomputable def c3726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c3726trl c3726trr
noncomputable def c3726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c3726tl c3726tr
noncomputable def c3726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3726t⟩
theorem c3726tll_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726tll.values = true := by
  decide +kernel
theorem c3726tlr_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726tlr.values = true := by
  decide +kernel
theorem c3726tl_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c3726tll c3726tlr (by decide +kernel) c3726tll_closed c3726tlr_closed
theorem c3726trl_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726trl.values = true := by
  decide +kernel
theorem c3726trr_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726trr.values = true := by
  decide +kernel
theorem c3726tr_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c3726trl c3726trr (by decide +kernel) c3726trl_closed c3726trr_closed
theorem c3726t_closed : every (GhostNGram.checkLocal c3726M c3726S 2) c3726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c3726tl c3726tr (by decide +kernel) c3726tl_closed c3726tr_closed
noncomputable def c3726 : VerifiedNonhalting4 := ⟨c3726M,
  GhostNGram.check_neverHalts c3726M c3726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3726t_closed)⟩
noncomputable def c3727M : Machine 4 := unpackMachine4 15276869237
noncomputable def c3727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f833e3337ccd30f80f133c7c3000c3030f033cf1
noncomputable def c3727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33cfcf3f0fcffefffbcfefcf8cfe0ffbc33
noncomputable def c3727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3727tl c3727tr
noncomputable def c3727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3727t⟩
theorem c3727tl_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727tl.values = true := by
  decide +kernel
theorem c3727tr_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727tr.values = true := by
  decide +kernel
theorem c3727t_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3727tl c3727tr (by decide +kernel) c3727tl_closed c3727tr_closed
noncomputable def c3727 : VerifiedNonhalting4 := ⟨c3727M,
  GhostNGram.check_neverHalts c3727M c3727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3727t_closed)⟩
noncomputable def c3728M : Machine 4 := unpackMachine4 15276869337
noncomputable def c3728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf8ccdf334c3e3033c0c00c3c3000300f1
noncomputable def c3728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf3f3cfc3f3ffbffe33fbcfe0ffbc33
noncomputable def c3728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3728tl c3728tr
noncomputable def c3728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3728t⟩
theorem c3728tl_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728tl.values = true := by
  decide +kernel
theorem c3728tr_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728tr.values = true := by
  decide +kernel
theorem c3728t_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3728tl c3728tr (by decide +kernel) c3728tl_closed c3728tr_closed
noncomputable def c3728 : VerifiedNonhalting4 := ⟨c3728M,
  GhostNGram.check_neverHalts c3728M c3728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3728t_closed)⟩
noncomputable def c3729M : Machine 4 := unpackMachine4 15276869357
noncomputable def c3729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3ef0f803e30f833e3334c0df037c0c00c3c3003c7ccd
noncomputable def c3729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f33cfcf3f0ffffe30cc3fe33fbcfe3ffbc33
noncomputable def c3729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3729tl c3729tr
noncomputable def c3729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3729t⟩
theorem c3729tl_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729tl.values = true := by
  decide +kernel
theorem c3729tr_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729tr.values = true := by
  decide +kernel
theorem c3729t_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3729tl c3729tr (by decide +kernel) c3729tl_closed c3729tr_closed
noncomputable def c3729 : VerifiedNonhalting4 := ⟨c3729M,
  GhostNGram.check_neverHalts c3729M c3729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3729t_closed)⟩
noncomputable def c3730M : Machine 4 := unpackMachine4 15276869377
noncomputable def c3730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcf8c3ef0f833e03c4ccd00c3c30f033ccd
noncomputable def c3730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3730tl c3730tr
noncomputable def c3730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3730t⟩
theorem c3730tl_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730tl.values = true := by
  decide +kernel
theorem c3730tr_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730tr.values = true := by
  decide +kernel
theorem c3730t_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3730tl c3730tr (by decide +kernel) c3730tl_closed c3730tr_closed
noncomputable def c3730 : VerifiedNonhalting4 := ⟨c3730M,
  GhostNGram.check_neverHalts c3730M c3730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3730t_closed)⟩
noncomputable def c3731M : Machine 4 := unpackMachine4 15276869397
noncomputable def c3731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33f8c3e0cf8f3e03c4ccd00c3c30f033ccd
noncomputable def c3731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccfff0cccf30ff8ffefffbcf3
noncomputable def c3731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3731tl c3731tr
noncomputable def c3731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3731t⟩
theorem c3731tl_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731tl.values = true := by
  decide +kernel
theorem c3731tr_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731tr.values = true := by
  decide +kernel
theorem c3731t_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3731tl c3731tr (by decide +kernel) c3731tl_closed c3731tr_closed
noncomputable def c3731 : VerifiedNonhalting4 := ⟨c3731M,
  GhostNGram.check_neverHalts c3731M c3731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3731t_closed)⟩
noncomputable def c3732M : Machine 4 := unpackMachine4 15276869437
noncomputable def c3732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3e0cf8f3e03c4ccd00c3c30f0f3ccd
noncomputable def c3732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3732tl c3732tr
noncomputable def c3732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3732t⟩
theorem c3732tl_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732tl.values = true := by
  decide +kernel
theorem c3732tr_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732tr.values = true := by
  decide +kernel
theorem c3732t_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3732tl c3732tr (by decide +kernel) c3732tl_closed c3732tr_closed
noncomputable def c3732 : VerifiedNonhalting4 := ⟨c3732M,
  GhostNGram.check_neverHalts c3732M c3732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3732t_closed)⟩
noncomputable def c3733M : Machine 4 := unpackMachine4 15276869497
noncomputable def c3733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3e0cf8f3e03c4ccd00c3c30f0f3ccd
noncomputable def c3733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3733tl c3733tr
noncomputable def c3733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3733t⟩
theorem c3733tl_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tl.values = true := by
  decide +kernel
theorem c3733tr_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tr.values = true := by
  decide +kernel
theorem c3733t_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3733tl c3733tr (by decide +kernel) c3733tl_closed c3733tr_closed
noncomputable def c3733 : VerifiedNonhalting4 := ⟨c3733M,
  GhostNGram.check_neverHalts c3733M c3733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3733t_closed)⟩
noncomputable def c3734M : Machine 4 := unpackMachine4 15276869537
noncomputable def c3734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3e0cf8ccd03c43f1f334ffcf3f03fcf0f0030f0c03f033f3ffc
noncomputable def c3734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fcff3ffcccff33cfffef0cc3fe33fbcfe3ffbcf3
noncomputable def c3734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3734tl c3734tr
noncomputable def c3734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3734t⟩
theorem c3734tl_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734tl.values = true := by
  decide +kernel
theorem c3734tr_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734tr.values = true := by
  decide +kernel
theorem c3734t_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3734tl c3734tr (by decide +kernel) c3734tl_closed c3734tr_closed
noncomputable def c3734 : VerifiedNonhalting4 := ⟨c3734M,
  GhostNGram.check_neverHalts c3734M c3734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3734t_closed)⟩
noncomputable def c3735M : Machine 4 := unpackMachine4 15276869557
noncomputable def c3735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3e0cf8f3e03c4ccd00c3c30f0f3ccd
noncomputable def c3735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3735tl c3735tr
noncomputable def c3735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3735t⟩
theorem c3735tl_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735tl.values = true := by
  decide +kernel
theorem c3735tr_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735tr.values = true := by
  decide +kernel
theorem c3735t_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3735tl c3735tr (by decide +kernel) c3735tl_closed c3735tr_closed
noncomputable def c3735 : VerifiedNonhalting4 := ⟨c3735M,
  GhostNGram.check_neverHalts c3735M c3735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3735t_closed)⟩
noncomputable def c3736M : Machine 4 := unpackMachine4 15276869577
noncomputable def c3736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3e0cf8f3e03c4ccd00c3c30f0f3ccd
noncomputable def c3736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3736tl c3736tr
noncomputable def c3736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3736t⟩
theorem c3736tl_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736tl.values = true := by
  decide +kernel
theorem c3736tr_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736tr.values = true := by
  decide +kernel
theorem c3736t_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3736tl c3736tr (by decide +kernel) c3736tl_closed c3736tr_closed
noncomputable def c3736 : VerifiedNonhalting4 := ⟨c3736M,
  GhostNGram.check_neverHalts c3736M c3736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3736t_closed)⟩
noncomputable def c3737M : Machine 4 := unpackMachine4 15276869597
noncomputable def c3737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3e0cf8f3e03c4ccd00c3c30f0f3ccd
noncomputable def c3737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3737tl c3737tr
noncomputable def c3737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3737t⟩
theorem c3737tl_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737tl.values = true := by
  decide +kernel
theorem c3737tr_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737tr.values = true := by
  decide +kernel
theorem c3737t_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3737tl c3737tr (by decide +kernel) c3737tl_closed c3737tr_closed
noncomputable def c3737 : VerifiedNonhalting4 := ⟨c3737M,
  GhostNGram.check_neverHalts c3737M c3737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3737t_closed)⟩
noncomputable def c3738M : Machine 4 := unpackMachine4 15277197217
noncomputable def c3738tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc033f03cfc3f3f0ffcc0f0f0000c3f030ff0c0fcf0
noncomputable def c3738tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd3c334fccd0cf340c0dfffc000f1000340f0d
noncomputable def c3738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c3738tll c3738tlr
noncomputable def c3738trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0330c3f83cfe000cc303e3ff3400c2033083c3e
noncomputable def c3738trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f0ccfc0f3f0fcfcf03f3f0cc0f333fcccfc3f
noncomputable def c3738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c3738trl c3738trr
noncomputable def c3738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c3738tl c3738tr
noncomputable def c3738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3738t⟩
theorem c3738tll_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738tll.values = true := by
  decide +kernel
theorem c3738tlr_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738tlr.values = true := by
  decide +kernel
theorem c3738tl_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c3738tll c3738tlr (by decide +kernel) c3738tll_closed c3738tlr_closed
theorem c3738trl_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738trl.values = true := by
  decide +kernel
theorem c3738trr_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738trr.values = true := by
  decide +kernel
theorem c3738tr_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c3738trl c3738trr (by decide +kernel) c3738trl_closed c3738trr_closed
theorem c3738t_closed : every (GhostNGram.checkLocal c3738M c3738S 2) c3738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c3738tl c3738tr (by decide +kernel) c3738tl_closed c3738tr_closed
noncomputable def c3738 : VerifiedNonhalting4 := ⟨c3738M,
  GhostNGram.check_neverHalts c3738M c3738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3738t_closed)⟩
noncomputable def c3739M : Machine 4 := unpackMachine4 15277517217
noncomputable def c3739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3400f13c33433f0000c3f0303c3c03ff0
noncomputable def c3739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcf03f0ccfcf03303308303e0c3f80f33
noncomputable def c3739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3739tl c3739tr
noncomputable def c3739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3739t⟩
theorem c3739tl_closed : every (GhostNGram.checkLocal c3739M c3739S 2) c3739tl.values = true := by
  decide +kernel
theorem c3739tr_closed : every (GhostNGram.checkLocal c3739M c3739S 2) c3739tr.values = true := by
  decide +kernel
theorem c3739t_closed : every (GhostNGram.checkLocal c3739M c3739S 2) c3739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3739tl c3739tr (by decide +kernel) c3739tl_closed c3739tr_closed
noncomputable def c3739 : VerifiedNonhalting4 := ⟨c3739M,
  GhostNGram.check_neverHalts c3739M c3739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3739t_closed)⟩
noncomputable def c3740M : Machine 4 := unpackMachine4 15277997217
noncomputable def c3740tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc3f0f03f3c3fcf0fccc3ff30000c3f030ff0c0f0f0
noncomputable def c3740tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cd03f34f0cd3f33433cd00cc400f10ffc0fff0fffc0030d
noncomputable def c3740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c3740tll c3740tlr
noncomputable def c3740trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033030cc3c3e0c3f83cfe033083cc23ff3400c20c308303e
noncomputable def c3740trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfcf33f03cfc3f3f3c0fcfc3f3cccc0f333fccc333f
noncomputable def c3740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c3740trl c3740trr
noncomputable def c3740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c3740tl c3740tr
noncomputable def c3740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3740t⟩
theorem c3740tll_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740tll.values = true := by
  decide +kernel
theorem c3740tlr_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740tlr.values = true := by
  decide +kernel
theorem c3740tl_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c3740tll c3740tlr (by decide +kernel) c3740tll_closed c3740tlr_closed
theorem c3740trl_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740trl.values = true := by
  decide +kernel
theorem c3740trr_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740trr.values = true := by
  decide +kernel
theorem c3740tr_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c3740trl c3740trr (by decide +kernel) c3740trl_closed c3740trr_closed
theorem c3740t_closed : every (GhostNGram.checkLocal c3740M c3740S 2) c3740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c3740tl c3740tr (by decide +kernel) c3740tl_closed c3740tr_closed
noncomputable def c3740 : VerifiedNonhalting4 := ⟨c3740M,
  GhostNGram.check_neverHalts c3740M c3740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3740t_closed)⟩
noncomputable def c3741M : Machine 4 := unpackMachine4 15278157217
noncomputable def c3741tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc3f0f03f3c3fcf0fccc3ff30000c3f030ff0c0f0f0
noncomputable def c3741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f34fccd0cf34f3cdfffc000f1fcfc03ff03ffc0f0cd
noncomputable def c3741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c3741tll c3741tlr
noncomputable def c3741trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc3c3e0c3f83cfe00c080cc23ff34000203008303e
noncomputable def c3741trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfcf33f03cfc3f3f3c0fcfc3f3cccc0f333fccc333f
noncomputable def c3741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c3741trl c3741trr
noncomputable def c3741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c3741tl c3741tr
noncomputable def c3741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3741t⟩
theorem c3741tll_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tll.values = true := by
  decide +kernel
theorem c3741tlr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tlr.values = true := by
  decide +kernel
theorem c3741tl_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c3741tll c3741tlr (by decide +kernel) c3741tll_closed c3741tlr_closed
theorem c3741trl_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741trl.values = true := by
  decide +kernel
theorem c3741trr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741trr.values = true := by
  decide +kernel
theorem c3741tr_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c3741trl c3741trr (by decide +kernel) c3741trl_closed c3741trr_closed
theorem c3741t_closed : every (GhostNGram.checkLocal c3741M c3741S 2) c3741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c3741tl c3741tr (by decide +kernel) c3741tl_closed c3741tr_closed
noncomputable def c3741 : VerifiedNonhalting4 := ⟨c3741M,
  GhostNGram.check_neverHalts c3741M c3741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3741t_closed)⟩
noncomputable def c3742M : Machine 4 := unpackMachine4 15278317217
noncomputable def c3742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0ffc000f13c334fcf0000c3f0303c3c033f0
noncomputable def c3742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03cccf03f0ccfcf03303308303e0c3f80333
noncomputable def c3742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3742tl c3742tr
noncomputable def c3742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3742t⟩
theorem c3742tl_closed : every (GhostNGram.checkLocal c3742M c3742S 2) c3742tl.values = true := by
  decide +kernel
theorem c3742tr_closed : every (GhostNGram.checkLocal c3742M c3742S 2) c3742tr.values = true := by
  decide +kernel
theorem c3742t_closed : every (GhostNGram.checkLocal c3742M c3742S 2) c3742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3742tl c3742tr (by decide +kernel) c3742tl_closed c3742tr_closed
noncomputable def c3742 : VerifiedNonhalting4 := ⟨c3742M,
  GhostNGram.check_neverHalts c3742M c3742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3742t_closed)⟩
noncomputable def c3743M : Machine 4 := unpackMachine4 15278797217
noncomputable def c3743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc34f0cd0ffc000f10cc34f0f03f3c03330000c3f0300fcc033f0
noncomputable def c3743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc0f3f03cccf03f030fc30fe3c0cc0cf20cf340fcd0c0f80333
noncomputable def c3743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c3743tl c3743tr
noncomputable def c3743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3743t⟩
theorem c3743tl_closed : every (GhostNGram.checkLocal c3743M c3743S 2) c3743tl.values = true := by
  decide +kernel
theorem c3743tr_closed : every (GhostNGram.checkLocal c3743M c3743S 2) c3743tr.values = true := by
  decide +kernel
theorem c3743t_closed : every (GhostNGram.checkLocal c3743M c3743S 2) c3743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c3743tl c3743tr (by decide +kernel) c3743tl_closed c3743tr_closed
noncomputable def c3743 : VerifiedNonhalting4 := ⟨c3743M,
  GhostNGram.check_neverHalts c3743M c3743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3743t_closed)⟩
noncomputable def c3744M : Machine 4 := unpackMachine4 15279117217
noncomputable def c3744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf34fff0003c4f0cd0cfc0f3f0000c3f0303c3c03ff0
noncomputable def c3744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcf03f0ccfc0f3f0c3f8f0330ff340cf20c0f80f33
noncomputable def c3744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3744tl c3744tr
noncomputable def c3744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3744t⟩
theorem c3744tl_closed : every (GhostNGram.checkLocal c3744M c3744S 2) c3744tl.values = true := by
  decide +kernel
theorem c3744tr_closed : every (GhostNGram.checkLocal c3744M c3744S 2) c3744tr.values = true := by
  decide +kernel
theorem c3744t_closed : every (GhostNGram.checkLocal c3744M c3744S 2) c3744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3744tl c3744tr (by decide +kernel) c3744tl_closed c3744tr_closed
noncomputable def c3744 : VerifiedNonhalting4 := ⟨c3744M,
  GhostNGram.check_neverHalts c3744M c3744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3744t_closed)⟩
noncomputable def c3745M : Machine 4 := unpackMachine4 15279597217
noncomputable def c3745tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33433cd003c4fff0fffc003f1fcfc033f03cfc0f0f0000c3f0303f3c03ff0
noncomputable def c3745tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f3fcfc333f03cccf03f03cfc30fe0f3f80cf20ff34ffcd0c0f8f033
noncomputable def c3745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3745tl c3745tr
noncomputable def c3745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3745t⟩
theorem c3745tl_closed : every (GhostNGram.checkLocal c3745M c3745S 2) c3745tl.values = true := by
  decide +kernel
theorem c3745tr_closed : every (GhostNGram.checkLocal c3745M c3745S 2) c3745tr.values = true := by
  decide +kernel
theorem c3745t_closed : every (GhostNGram.checkLocal c3745M c3745S 2) c3745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3745tl c3745tr (by decide +kernel) c3745tl_closed c3745tr_closed
noncomputable def c3745 : VerifiedNonhalting4 := ⟨c3745M,
  GhostNGram.check_neverHalts c3745M c3745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3745t_closed)⟩
noncomputable def c3746M : Machine 4 := unpackMachine4 15279757217
noncomputable def c3746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3400f13c33433cd3f3c033f0000c3f0303c3c03ff0
noncomputable def c3746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03cccf03f0ccfc30fe00fc80ff20c0f8f033
noncomputable def c3746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c3746tl c3746tr
noncomputable def c3746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3746t⟩
theorem c3746tl_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746tl.values = true := by
  decide +kernel
theorem c3746tr_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746tr.values = true := by
  decide +kernel
theorem c3746t_closed : every (GhostNGram.checkLocal c3746M c3746S 2) c3746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c3746tl c3746tr (by decide +kernel) c3746tl_closed c3746tr_closed
noncomputable def c3746 : VerifiedNonhalting4 := ⟨c3746M,
  GhostNGram.check_neverHalts c3746M c3746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3746t_closed)⟩
noncomputable def c3747M : Machine 4 := unpackMachine4 15279917217
noncomputable def c3747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3400f13c33433cd3f3c033f0000c3f0303c3c03ff0
noncomputable def c3747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0ff33c0fc333f3c0cc0f3303fc8303e0c3f803f3
noncomputable def c3747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c3747tl c3747tr
noncomputable def c3747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3747t⟩
theorem c3747tl_closed : every (GhostNGram.checkLocal c3747M c3747S 2) c3747tl.values = true := by
  decide +kernel
theorem c3747tr_closed : every (GhostNGram.checkLocal c3747M c3747S 2) c3747tr.values = true := by
  decide +kernel
theorem c3747t_closed : every (GhostNGram.checkLocal c3747M c3747S 2) c3747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c3747tl c3747tr (by decide +kernel) c3747tl_closed c3747tr_closed
noncomputable def c3747 : VerifiedNonhalting4 := ⟨c3747M,
  GhostNGram.check_neverHalts c3747M c3747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3747t_closed)⟩
noncomputable def c3748M : Machine 4 := unpackMachine4 15276933257
noncomputable def c3748tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x362d7950000d78ca040000e2d795000a01ee97000280716d0000b16c5b4000000032812ae601c50d0ab9c5b16a0000b16ee8b000045af18000000000600b7c80001802ae601c5a80ab9c5b1434
noncomputable def c3748tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55b62d9bf016e000327c0558e2d9bf000a001eeb8002800058e000b16bd6380558000383016838b63b405b8003de50168000e3b40558e2ddcd5cd038b6315734362d8c50156d8b773405a362d8ed
noncomputable def c3748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594506623173) c3748tl c3748tr
noncomputable def c3748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x116c4038c5af6c5a38b40018000), (unpackWindows 5 3 5 0xb72ae602ac0028000), c3748t⟩
theorem c3748tl_closed : every (GhostNGram.checkLocal c3748M c3748S 2) c3748tl.values = true := by
  decide +kernel
theorem c3748tr_closed : every (GhostNGram.checkLocal c3748M c3748S 2) c3748tr.values = true := by
  decide +kernel
theorem c3748t_closed : every (GhostNGram.checkLocal c3748M c3748S 2) c3748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594506623173) c3748tl c3748tr (by decide +kernel) c3748tl_closed c3748tr_closed
noncomputable def c3748 : VerifiedNonhalting4 := ⟨c3748M,
  GhostNGram.check_neverHalts c3748M c3748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3748t_closed)⟩
noncomputable def c3749M : Machine 4 := unpackMachine4 15276933277
noncomputable def c3749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdff300f1c3c73cc00c3c300f30fcc
noncomputable def c3749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fccfe30f80fec3fbcfe
noncomputable def c3749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3749tl c3749tr
noncomputable def c3749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3749t⟩
theorem c3749tl_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749tl.values = true := by
  decide +kernel
theorem c3749tr_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749tr.values = true := by
  decide +kernel
theorem c3749t_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3749tl c3749tr (by decide +kernel) c3749tl_closed c3749tr_closed
noncomputable def c3749 : VerifiedNonhalting4 := ⟨c3749M,
  GhostNGram.check_neverHalts c3749M c3749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3749t_closed)⟩
noncomputable def c3750M : Machine 4 := unpackMachine4 15276933357
noncomputable def c3750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10cf303fcc003c7f3f0000c3f030033c3fff0
noncomputable def c3750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcf0333c0fc30fe3c3f4fffd0c0f83cfe
noncomputable def c3750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c3750tl c3750tr
noncomputable def c3750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3750t⟩
theorem c3750tl_closed : every (GhostNGram.checkLocal c3750M c3750S 2) c3750tl.values = true := by
  decide +kernel
theorem c3750tr_closed : every (GhostNGram.checkLocal c3750M c3750S 2) c3750tr.values = true := by
  decide +kernel
theorem c3750t_closed : every (GhostNGram.checkLocal c3750M c3750S 2) c3750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c3750tl c3750tr (by decide +kernel) c3750tl_closed c3750tr_closed
noncomputable def c3750 : VerifiedNonhalting4 := ⟨c3750M,
  GhostNGram.check_neverHalts c3750M c3750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3750t_closed)⟩
noncomputable def c3751M : Machine 4 := unpackMachine4 15276933377
noncomputable def c3751tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f4f3ccfcf3000f13c333f0cc000c3f030fc03033cc
noncomputable def c3751tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f83f3e3fcfbff3e3ccfbf33e3c0fbf03e0ccf80f3e
noncomputable def c3751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c3751tll c3751tlr
noncomputable def c3751trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0333c3ccfffeffff8f033fcff80ffefc3f833fe3cff83ffe
noncomputable def c3751trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0ff0cffcf3ff3c0fff03f0cfccf3f3fcfccf0ff
noncomputable def c3751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c3751trl c3751trr
noncomputable def c3751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c3751tl c3751tr
noncomputable def c3751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3751t⟩
theorem c3751tll_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751tll.values = true := by
  decide +kernel
theorem c3751tlr_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751tlr.values = true := by
  decide +kernel
theorem c3751tl_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c3751tll c3751tlr (by decide +kernel) c3751tll_closed c3751tlr_closed
theorem c3751trl_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751trl.values = true := by
  decide +kernel
theorem c3751trr_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751trr.values = true := by
  decide +kernel
theorem c3751tr_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c3751trl c3751trr (by decide +kernel) c3751trl_closed c3751trr_closed
theorem c3751t_closed : every (GhostNGram.checkLocal c3751M c3751S 2) c3751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c3751tl c3751tr (by decide +kernel) c3751tl_closed c3751tr_closed
noncomputable def c3751 : VerifiedNonhalting4 := ⟨c3751M,
  GhostNGram.check_neverHalts c3751M c3751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3751t_closed)⟩
noncomputable def c3752M : Machine 4 := unpackMachine4 15276933397
noncomputable def c3752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc7ffcc003c7f3ccfc33033cc0ff33fff003fc03ff00cfc00030fc0c3f0f0fcfc3f00c
noncomputable def c3752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcf3ff03cfcf03f3ccfcff3f0fff830fe0cff8fffd3cff40ffd0c0f8f033
noncomputable def c3752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3752tl c3752tr
noncomputable def c3752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3752t⟩
theorem c3752tl_closed : every (GhostNGram.checkLocal c3752M c3752S 2) c3752tl.values = true := by
  decide +kernel
theorem c3752tr_closed : every (GhostNGram.checkLocal c3752M c3752S 2) c3752tr.values = true := by
  decide +kernel
theorem c3752t_closed : every (GhostNGram.checkLocal c3752M c3752S 2) c3752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3752tl c3752tr (by decide +kernel) c3752tl_closed c3752tr_closed
noncomputable def c3752 : VerifiedNonhalting4 := ⟨c3752M,
  GhostNGram.check_neverHalts c3752M c3752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3752t_closed)⟩
noncomputable def c3753M : Machine 4 := unpackMachine4 15276933457
noncomputable def c3753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfef3f4c3ef3fbffc03c43fc00c3c303ff0cfd
noncomputable def c3753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3753t⟩
theorem c3753t_closed : every (GhostNGram.checkLocal c3753M c3753S 1) c3753t.values = true := by
  decide +kernel
noncomputable def c3753 : VerifiedNonhalting4 := ⟨c3753M,
  GhostNGram.check_neverHalts c3753M c3753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3753t_closed)⟩
noncomputable def c3754M : Machine 4 := unpackMachine4 15276933477
noncomputable def c3754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfef3f4c3ef3fbffc03c43fc00c3c303ff0cfd
noncomputable def c3754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3754t⟩
theorem c3754t_closed : every (GhostNGram.checkLocal c3754M c3754S 1) c3754t.values = true := by
  decide +kernel
noncomputable def c3754 : VerifiedNonhalting4 := ⟨c3754M,
  GhostNGram.check_neverHalts c3754M c3754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3754t_closed)⟩
noncomputable def c3755M : Machine 4 := unpackMachine4 15276933577
noncomputable def c3755tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fe0c3f8f0fefc3f400f13c3f4303e3cff3f0fc0cff3f03c000c3f0303c3f3f3fc
noncomputable def c3755tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3fffc3fff03f3c3fc33ff3c0ccfffeffff80ffe3cffbf3fe0fff8f03f
noncomputable def c3755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c3755tl c3755tr
noncomputable def c3755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3755t⟩
theorem c3755tl_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tl.values = true := by
  decide +kernel
theorem c3755tr_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tr.values = true := by
  decide +kernel
theorem c3755t_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c3755tl c3755tr (by decide +kernel) c3755tl_closed c3755tr_closed
noncomputable def c3755 : VerifiedNonhalting4 := ⟨c3755M,
  GhostNGram.check_neverHalts c3755M c3755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3755t_closed)⟩
noncomputable def c3756M : Machine 4 := unpackMachine4 15276933597
noncomputable def c3756t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc30fe3c0ccf03f003c4f0fd000c3f0300cff0303e
noncomputable def c3756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3756t⟩
theorem c3756t_closed : every (GhostNGram.checkLocal c3756M c3756S 2) c3756t.values = true := by
  decide +kernel
noncomputable def c3756 : VerifiedNonhalting4 := ⟨c3756M,
  GhostNGram.check_neverHalts c3756M c3756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3756t_closed)⟩
noncomputable def c3757M : Machine 4 := unpackMachine4 15276941257
noncomputable def c3757tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b78000048d00003fe5e55b5bff2f87c0000000ca040007f2f2812d6e000e1f1b5b800387c00000000600bbe80001806efa0000600b5bff2f87c
noncomputable def c3757tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b5bff336c1000b97ff354b5b80096c16d6e0025b04b5bff336c16d6effe5ed6b780ff99bd2d6e3fe5ed5b5b8ff97b52d6effe5ed6b783ff99bd
noncomputable def c3757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67082133) c3757tll c3757tlr
noncomputable def c3757trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28ff9abe000affe6af8002800058eadda0002a980028007daeadda01ff3b405d8003ff5016bfcbff76edaff2ffdd000a01ff3b6edd8003ff5
noncomputable def c3757trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb6b97fef9c05a807fbe7bb6a01fef9c05ae5ffbe7bb6a0000e0c05d8000e9faddaffe6b3ab768007dd601560000e0eedd8000e9f
noncomputable def c3757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986763852494) c3757trl c3757trr
noncomputable def c3757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986854055125) c3757tl c3757tr
noncomputable def c3757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x197fc03fbff91ff3fcbc0018000), (unpackWindows 9 3 5 0x5dbb0176dadcb5bddb5016b5bb40028000), c3757t⟩
theorem c3757tll_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757tll.values = true := by
  decide +kernel
theorem c3757tlr_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757tlr.values = true := by
  decide +kernel
theorem c3757tl_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67082133) c3757tll c3757tlr (by decide +kernel) c3757tll_closed c3757tlr_closed
theorem c3757trl_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757trl.values = true := by
  decide +kernel
theorem c3757trr_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757trr.values = true := by
  decide +kernel
theorem c3757tr_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986763852494) c3757trl c3757trr (by decide +kernel) c3757trl_closed c3757trr_closed
theorem c3757t_closed : every (GhostNGram.checkLocal c3757M c3757S 2) c3757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986854055125) c3757tl c3757tr (by decide +kernel) c3757tl_closed c3757tr_closed
noncomputable def c3757 : VerifiedNonhalting4 := ⟨c3757M,
  GhostNGram.check_neverHalts c3757M c3757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3757t_closed)⟩
noncomputable def c3758M : Machine 4 := unpackMachine4 15276941457
noncomputable def c3758tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1fcbca04b5bce6d8fc0000000ca04b5b812d8fc00000000600bbe80001802d6e000e3f0b5ba66d8fc
noncomputable def c3758tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6e04cdb16b78ce739b52d6e0025b16b7881339b500003fe5e5400037f9795ade200266d6b78a6739b5
noncomputable def c3758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987283973261) c3758tll c3758tlr
noncomputable def c3758trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x176000ffd405ace6dfdd000a01ff3b405a812dfdd2d6f39cdb14002a5bfcd5000b36ff35405aa66dfdd
noncomputable def c3758trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16b36fef9c05a807fbe7016a96fef9c0558000383000a001f6b80028ff9abe000adfe6af805d8000e9f
noncomputable def c3758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c3758trl c3758trr
noncomputable def c3758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780516406981) c3758tl c3758tr
noncomputable def c3758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x26dfa5bf00fedfe47fcce734ce604ce736a66d025a00240018000), (unpackWindows 5 3 5 0xbb2d6e02d40028000), c3758t⟩
theorem c3758tll_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758tll.values = true := by
  decide +kernel
theorem c3758tlr_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758tlr.values = true := by
  decide +kernel
theorem c3758tl_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987283973261) c3758tll c3758tlr (by decide +kernel) c3758tll_closed c3758tlr_closed
theorem c3758trl_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758trl.values = true := by
  decide +kernel
theorem c3758trr_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758trr.values = true := by
  decide +kernel
theorem c3758tr_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c3758trl c3758trr (by decide +kernel) c3758trl_closed c3758trr_closed
theorem c3758t_closed : every (GhostNGram.checkLocal c3758M c3758S 2) c3758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780516406981) c3758tl c3758tr (by decide +kernel) c3758tl_closed c3758tr_closed
noncomputable def c3758 : VerifiedNonhalting4 := ⟨c3758M,
  GhostNGram.check_neverHalts c3758M c3758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3758t_closed)⟩
noncomputable def c3759M : Machine 4 := unpackMachine4 15276941477
noncomputable def c3759tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6ead2812c67baadfb1f19eeab7ec0000000ca04b1980037ec00000000600b7c80001807df20000601f1980037ec
noncomputable def c3759tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26f8eeabdcd000b55eeb16337d57bac50163baaf734b19af755bd0000bdd5a54b198f755bd7c663dd56f5f19af755bd
noncomputable def c3759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16209557) c3759tll c3759tlr
noncomputable def c3759trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2337af758ae000a001ee9a3378007ba68cde3dd62b8002800048e8cde01eeb7405b8003de59bee000f796337800048e
noncomputable def c3759trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26f8d57b9d7016201ee75e6f8807b9d7016355ee75c05b8000c9f000abdd62d805480003839bd20000e0e6fb8000c9f
noncomputable def c3759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687298742) c3759trl c3759trr
noncomputable def c3759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671595229) c3759tl c3759tr
noncomputable def c3759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x155ec03daf751eebbaac0018000), (unpackWindows 9 3 5 0x4df7016ef8ccb19cdf1016319bc0028000), c3759t⟩
theorem c3759tll_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759tll.values = true := by
  decide +kernel
theorem c3759tlr_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759tlr.values = true := by
  decide +kernel
theorem c3759tl_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16209557) c3759tll c3759tlr (by decide +kernel) c3759tll_closed c3759tlr_closed
theorem c3759trl_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759trl.values = true := by
  decide +kernel
theorem c3759trr_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759trr.values = true := by
  decide +kernel
theorem c3759tr_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687298742) c3759trl c3759trr (by decide +kernel) c3759trl_closed c3759trr_closed
theorem c3759t_closed : every (GhostNGram.checkLocal c3759M c3759S 2) c3759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671595229) c3759tl c3759tr (by decide +kernel) c3759tl_closed c3759tr_closed
noncomputable def c3759 : VerifiedNonhalting4 := ⟨c3759M,
  GhostNGram.check_neverHalts c3759M c3759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3759t_closed)⟩
noncomputable def c3760M : Machine 4 := unpackMachine4 15276949237
noncomputable def c3760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf133f7cfdf0300f100c3030f0c0cf1
noncomputable def c3760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcffe33fbcfe0ffbffe
noncomputable def c3760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3760tl c3760tr
noncomputable def c3760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3760t⟩
theorem c3760tl_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760tl.values = true := by
  decide +kernel
theorem c3760tr_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760tr.values = true := by
  decide +kernel
theorem c3760t_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3760tl c3760tr (by decide +kernel) c3760tl_closed c3760tr_closed
noncomputable def c3760 : VerifiedNonhalting4 := ⟨c3760M,
  GhostNGram.check_neverHalts c3760M c3760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3760t_closed)⟩
noncomputable def c3761M : Machine 4 := unpackMachine4 15276949337
noncomputable def c3761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c4cfdf3f4c0c00c3c300033c0c
noncomputable def c3761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3761tl c3761tr
noncomputable def c3761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3761t⟩
theorem c3761tl_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761tl.values = true := by
  decide +kernel
theorem c3761tr_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761tr.values = true := by
  decide +kernel
theorem c3761t_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3761tl c3761tr (by decide +kernel) c3761tl_closed c3761tr_closed
noncomputable def c3761 : VerifiedNonhalting4 := ⟨c3761M,
  GhostNGram.check_neverHalts c3761M c3761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3761t_closed)⟩
noncomputable def c3762M : Machine 4 := unpackMachine4 15276949357
noncomputable def c3762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8cfdf3f4c3e03c4c3d00c3c30f033c3d
noncomputable def c3762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3762tl c3762tr
noncomputable def c3762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3762t⟩
theorem c3762tl_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762tl.values = true := by
  decide +kernel
theorem c3762tr_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762tr.values = true := by
  decide +kernel
theorem c3762t_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3762tl c3762tr (by decide +kernel) c3762tl_closed c3762tr_closed
noncomputable def c3762 : VerifiedNonhalting4 := ⟨c3762M,
  GhostNGram.check_neverHalts c3762M c3762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3762t_closed)⟩
noncomputable def c3763M : Machine 4 := unpackMachine4 15276949377
noncomputable def c3763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcfd30f80f100c3c30f030cfd
noncomputable def c3763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3763tl c3763tr
noncomputable def c3763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3763t⟩
theorem c3763tl_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763tl.values = true := by
  decide +kernel
theorem c3763tr_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763tr.values = true := by
  decide +kernel
theorem c3763t_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3763tl c3763tr (by decide +kernel) c3763tl_closed c3763tr_closed
noncomputable def c3763 : VerifiedNonhalting4 := ⟨c3763M,
  GhostNGram.check_neverHalts c3763M c3763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3763t_closed)⟩
noncomputable def c3764M : Machine 4 := unpackMachine4 15276949397
noncomputable def c3764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbcfd30f80f100c3c30f030cfd
noncomputable def c3764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc330ff8ffefff8c3f
noncomputable def c3764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3764tl c3764tr
noncomputable def c3764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3764t⟩
theorem c3764tl_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764tl.values = true := by
  decide +kernel
theorem c3764tr_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764tr.values = true := by
  decide +kernel
theorem c3764t_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3764tl c3764tr (by decide +kernel) c3764tl_closed c3764tr_closed
noncomputable def c3764 : VerifiedNonhalting4 := ⟨c3764M,
  GhostNGram.check_neverHalts c3764M c3764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3764t_closed)⟩
noncomputable def c3765M : Machine 4 := unpackMachine4 15276949437
noncomputable def c3765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c3765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3765t⟩
theorem c3765t_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765t.values = true := by
  decide +kernel
noncomputable def c3765 : VerifiedNonhalting4 := ⟨c3765M,
  GhostNGram.check_neverHalts c3765M c3765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3765t_closed)⟩
noncomputable def c3766M : Machine 4 := unpackMachine4 15276949497
noncomputable def c3766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c3766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3766t⟩
theorem c3766t_closed : every (GhostNGram.checkLocal c3766M c3766S 1) c3766t.values = true := by
  decide +kernel
noncomputable def c3766 : VerifiedNonhalting4 := ⟨c3766M,
  GhostNGram.check_neverHalts c3766M c3766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3766t_closed)⟩
noncomputable def c3767M : Machine 4 := unpackMachine4 15276949537
noncomputable def c3767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c3767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe30f8cfe0ffbc33
noncomputable def c3767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3767tl c3767tr
noncomputable def c3767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3767t⟩
theorem c3767tl_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767tl.values = true := by
  decide +kernel
theorem c3767tr_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767tr.values = true := by
  decide +kernel
theorem c3767t_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3767tl c3767tr (by decide +kernel) c3767tl_closed c3767tr_closed
noncomputable def c3767 : VerifiedNonhalting4 := ⟨c3767M,
  GhostNGram.check_neverHalts c3767M c3767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3767t_closed)⟩
noncomputable def c3768M : Machine 4 := unpackMachine4 15276949557
noncomputable def c3768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c3768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3768t⟩
theorem c3768t_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768t.values = true := by
  decide +kernel
noncomputable def c3768 : VerifiedNonhalting4 := ⟨c3768M,
  GhostNGram.check_neverHalts c3768M c3768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3768t_closed)⟩
noncomputable def c3769M : Machine 4 := unpackMachine4 15276949577
noncomputable def c3769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c3769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3769t⟩
theorem c3769t_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769t.values = true := by
  decide +kernel
noncomputable def c3769 : VerifiedNonhalting4 := ⟨c3769M,
  GhostNGram.check_neverHalts c3769M c3769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3769t_closed)⟩
noncomputable def c3770M : Machine 4 := unpackMachine4 15276949597
noncomputable def c3770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c3770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3770t⟩
theorem c3770t_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770t.values = true := by
  decide +kernel
noncomputable def c3770 : VerifiedNonhalting4 := ⟨c3770M,
  GhostNGram.check_neverHalts c3770M c3770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3770t_closed)⟩
noncomputable def c3771M : Machine 4 := unpackMachine4 15276957237
noncomputable def c3771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4ccc00c3c30c033ccc
noncomputable def c3771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc3f33fbcfef0cc3ff
noncomputable def c3771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3771tl c3771tr
noncomputable def c3771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3771t⟩
theorem c3771tl_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771tl.values = true := by
  decide +kernel
theorem c3771tr_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771tr.values = true := by
  decide +kernel
theorem c3771t_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3771tl c3771tr (by decide +kernel) c3771tl_closed c3771tr_closed
noncomputable def c3771 : VerifiedNonhalting4 := ⟨c3771M,
  GhostNGram.check_neverHalts c3771M c3771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3771t_closed)⟩
noncomputable def c3772M : Machine 4 := unpackMachine4 15276957277
noncomputable def c3772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03f8cfdf3f703ef3300f100c3c3033330f1
noncomputable def c3772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0ccc3f33fbcfe30cfc3f
noncomputable def c3772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3772tl c3772tr
noncomputable def c3772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3772t⟩
theorem c3772tl_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772tl.values = true := by
  decide +kernel
theorem c3772tr_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772tr.values = true := by
  decide +kernel
theorem c3772t_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3772tl c3772tr (by decide +kernel) c3772tl_closed c3772tr_closed
noncomputable def c3772 : VerifiedNonhalting4 := ⟨c3772M,
  GhostNGram.check_neverHalts c3772M c3772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3772t_closed)⟩
noncomputable def c3773M : Machine 4 := unpackMachine4 15276957297
noncomputable def c3773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0c3fbc0fd3c3f7f0fd3c333f0cc000c33030fc0c000f1
noncomputable def c3773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffcf03f0cffcf3ff3cfcff3f33fffbfffe3c0cfc03f
noncomputable def c3773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c3773tl c3773tr
noncomputable def c3773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3773t⟩
theorem c3773tl_closed : every (GhostNGram.checkLocal c3773M c3773S 2) c3773tl.values = true := by
  decide +kernel
theorem c3773tr_closed : every (GhostNGram.checkLocal c3773M c3773S 2) c3773tr.values = true := by
  decide +kernel
theorem c3773t_closed : every (GhostNGram.checkLocal c3773M c3773S 2) c3773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c3773tl c3773tr (by decide +kernel) c3773tl_closed c3773tr_closed
noncomputable def c3773 : VerifiedNonhalting4 := ⟨c3773M,
  GhostNGram.check_neverHalts c3773M c3773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3773t_closed)⟩
noncomputable def c3774M : Machine 4 := unpackMachine4 15276957337
noncomputable def c3774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c3774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4fccfc30cccf333fcc
noncomputable def c3774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c3774tll c3774tlr
noncomputable def c3774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfefff4c3e3cfbcfe
noncomputable def c3774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffff3ff3cfff3f0ffcff
noncomputable def c3774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3774trl c3774trr
noncomputable def c3774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3774tl c3774tr
noncomputable def c3774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3774t⟩
theorem c3774tll_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tll.values = true := by
  decide +kernel
theorem c3774tlr_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tlr.values = true := by
  decide +kernel
theorem c3774tl_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c3774tll c3774tlr (by decide +kernel) c3774tll_closed c3774tlr_closed
theorem c3774trl_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774trl.values = true := by
  decide +kernel
theorem c3774trr_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774trr.values = true := by
  decide +kernel
theorem c3774tr_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3774trl c3774trr (by decide +kernel) c3774trl_closed c3774trr_closed
theorem c3774t_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3774tl c3774tr (by decide +kernel) c3774tl_closed c3774tr_closed
noncomputable def c3774 : VerifiedNonhalting4 := ⟨c3774M,
  GhostNGram.check_neverHalts c3774M c3774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3774t_closed)⟩
noncomputable def c3775M : Machine 4 := unpackMachine4 15276957377
noncomputable def c3775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3efcfbc3ef3f4c3e0cfbccc03c7c0c00c3c303330cfd
noncomputable def c3775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc3333ccffef3f83fefffbcf3
noncomputable def c3775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3775tl c3775tr
noncomputable def c3775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3775t⟩
theorem c3775tl_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tl.values = true := by
  decide +kernel
theorem c3775tr_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tr.values = true := by
  decide +kernel
theorem c3775t_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3775tl c3775tr (by decide +kernel) c3775tl_closed c3775tr_closed
noncomputable def c3775 : VerifiedNonhalting4 := ⟨c3775M,
  GhostNGram.check_neverHalts c3775M c3775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3775t_closed)⟩
noncomputable def c3776M : Machine 4 := unpackMachine4 15276957437
noncomputable def c3776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3333fbcfef0ffcfd03c4cfd33f0030f0c3c3cf3f0c3e
noncomputable def c3776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3776t⟩
theorem c3776t_closed : every (GhostNGram.checkLocal c3776M c3776S 1) c3776t.values = true := by
  decide +kernel
noncomputable def c3776 : VerifiedNonhalting4 := ⟨c3776M,
  GhostNGram.check_neverHalts c3776M c3776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3776t_closed)⟩
noncomputable def c3777M : Machine 4 := unpackMachine4 15276957477
noncomputable def c3777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3333fbcfef0fcc3e33f7cfdf3f0030f0c0cfc03c7c3e
noncomputable def c3777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3777t⟩
theorem c3777t_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777t.values = true := by
  decide +kernel
noncomputable def c3777 : VerifiedNonhalting4 := ⟨c3777M,
  GhostNGram.check_neverHalts c3777M c3777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3777t_closed)⟩
noncomputable def c3778M : Machine 4 := unpackMachine4 15276957497
noncomputable def c3778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cccfef3fbc3ff3f40f133f4cfc00c3c30f3f0c3e
noncomputable def c3778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3778t⟩
theorem c3778t_closed : every (GhostNGram.checkLocal c3778M c3778S 1) c3778t.values = true := by
  decide +kernel
noncomputable def c3778 : VerifiedNonhalting4 := ⟨c3778M,
  GhostNGram.check_neverHalts c3778M c3778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3778t_closed)⟩
noncomputable def c3779M : Machine 4 := unpackMachine4 15276957537
noncomputable def c3779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3ff3fc3fff3f8ffef3f4c3e33fbc33
noncomputable def c3779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3779tl c3779tr
noncomputable def c3779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3779t⟩
theorem c3779tl_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779tl.values = true := by
  decide +kernel
theorem c3779tr_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779tr.values = true := by
  decide +kernel
theorem c3779t_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3779tl c3779tr (by decide +kernel) c3779tl_closed c3779tr_closed
noncomputable def c3779 : VerifiedNonhalting4 := ⟨c3779M,
  GhostNGram.check_neverHalts c3779M c3779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3779t_closed)⟩
noncomputable def c3780M : Machine 4 := unpackMachine4 15276957577
noncomputable def c3780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cfdf3f4c3e33f3cfc00c3c30f0f00f1
noncomputable def c3780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f0ff8ffefff8cff
noncomputable def c3780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3780tl c3780tr
noncomputable def c3780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3780t⟩
theorem c3780tl_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780tl.values = true := by
  decide +kernel
theorem c3780tr_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780tr.values = true := by
  decide +kernel
theorem c3780t_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3780tl c3780tr (by decide +kernel) c3780tl_closed c3780tr_closed
noncomputable def c3780 : VerifiedNonhalting4 := ⟨c3780M,
  GhostNGram.check_neverHalts c3780M c3780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3780t_closed)⟩
noncomputable def c3781M : Machine 4 := unpackMachine4 15276957597
noncomputable def c3781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cccfef3fbc3ff3f40f133f4cfc00c3c30f3f0c3e
noncomputable def c3781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3781t⟩
theorem c3781t_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781t.values = true := by
  decide +kernel
noncomputable def c3781 : VerifiedNonhalting4 := ⟨c3781M,
  GhostNGram.check_neverHalts c3781M c3781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3781t_closed)⟩
noncomputable def c3782M : Machine 4 := unpackMachine4 16557765337
noncomputable def c3782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f30f8cfef3fbc3103c4c0c00c000cf033c02
noncomputable def c3782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3782t⟩
theorem c3782t_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782t.values = true := by
  decide +kernel
noncomputable def c3782 : VerifiedNonhalting4 := ⟨c3782M,
  GhostNGram.check_neverHalts c3782M c3782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3782t_closed)⟩
noncomputable def c3783M : Machine 4 := unpackMachine4 16557765377
noncomputable def c3783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330ffcfe03f8cfe30ccc3ef00803ef0c40303033c0c03c7c3e
noncomputable def c3783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3783t⟩
theorem c3783t_closed : every (GhostNGram.checkLocal c3783M c3783S 1) c3783t.values = true := by
  decide +kernel
noncomputable def c3783 : VerifiedNonhalting4 := ⟨c3783M,
  GhostNGram.check_neverHalts c3783M c3783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3783t_closed)⟩
noncomputable def c3784M : Machine 4 := unpackMachine4 16557765397
noncomputable def c3784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cccfef3f803ff00bc3103c7c0c00c0c0c30c4c3e
noncomputable def c3784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3784t⟩
theorem c3784t_closed : every (GhostNGram.checkLocal c3784M c3784S 1) c3784t.values = true := by
  decide +kernel
noncomputable def c3784 : VerifiedNonhalting4 := ⟨c3784M,
  GhostNGram.check_neverHalts c3784M c3784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3784t_closed)⟩
noncomputable def c3785M : Machine 4 := unpackMachine4 16557765577
noncomputable def c3785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef0cc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c3785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3785t⟩
theorem c3785t_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785t.values = true := by
  decide +kernel
noncomputable def c3785 : VerifiedNonhalting4 := ⟨c3785M,
  GhostNGram.check_neverHalts c3785M c3785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3785t_closed)⟩
noncomputable def c3786M : Machine 4 := unpackMachine4 16558621217
noncomputable def c3786tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a7c985400033546152df201c98540003e4c2810001aa30a040003df26152df20000a04058b34f7c801632669f40058bdef7c80000000060325380001800163a7bdf200000003281
noncomputable def c3786tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x558000483016e000329c002e9f28b2000a0026eb8002bdf28b2000acd522c805b8e4cd65be4a0000e08002b34f945000af7be514002e9ef945000b266a974002800058e
noncomputable def c3786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3269141215517) c3786tl c3786tr
noncomputable def c3786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x126699aa69f27be401c99a7e9ef7bde39300018000), (unpackWindows 5 3 5 0x16f9016f7c940028000), c3786t⟩
theorem c3786tl_closed : every (GhostNGram.checkLocal c3786M c3786S 2) c3786tl.values = true := by
  decide +kernel
theorem c3786tr_closed : every (GhostNGram.checkLocal c3786M c3786S 2) c3786tr.values = true := by
  decide +kernel
theorem c3786t_closed : every (GhostNGram.checkLocal c3786M c3786S 2) c3786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3269141215517) c3786tl c3786tr (by decide +kernel) c3786tl_closed c3786tr_closed
noncomputable def c3786 : VerifiedNonhalting4 := ⟨c3786M,
  GhostNGram.check_neverHalts c3786M c3786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3786t_closed)⟩
noncomputable def c3787M : Machine 4 := unpackMachine4 16558629217
noncomputable def c3787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3ef0c8c3ef0fbc0d3337c3100c3c3003c7ccd
noncomputable def c3787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf3f3cfc3f3ffbffe33fbcfe0ffbc33
noncomputable def c3787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3787tl c3787tr
noncomputable def c3787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3787t⟩
theorem c3787tl_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787tl.values = true := by
  decide +kernel
theorem c3787tr_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787tr.values = true := by
  decide +kernel
theorem c3787t_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3787tl c3787tr (by decide +kernel) c3787tl_closed c3787tr_closed
noncomputable def c3787 : VerifiedNonhalting4 := ⟨c3787M,
  GhostNGram.check_neverHalts c3787M c3787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3787t_closed)⟩
noncomputable def c3788M : Machine 4 := unpackMachine4 16558637217
noncomputable def c3788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4ccdf3340f100c3c30f0c4cf1
noncomputable def c3788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc33f0f8cfef3fbc3f
noncomputable def c3788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3788tl c3788tr
noncomputable def c3788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3788t⟩
theorem c3788tl_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788tl.values = true := by
  decide +kernel
theorem c3788tr_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788tr.values = true := by
  decide +kernel
theorem c3788t_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3788tl c3788tr (by decide +kernel) c3788tl_closed c3788tr_closed
noncomputable def c3788 : VerifiedNonhalting4 := ⟨c3788M,
  GhostNGram.check_neverHalts c3788M c3788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3788t_closed)⟩
noncomputable def c3789M : Machine 4 := unpackMachine4 16558701217
noncomputable def c3789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c3c30f0c7c3d
noncomputable def c3789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfef0c8c3e33f8ffe
noncomputable def c3789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3789tl c3789tr
noncomputable def c3789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3789t⟩
theorem c3789tl_closed : every (GhostNGram.checkLocal c3789M c3789S 1) c3789tl.values = true := by
  decide +kernel
theorem c3789tr_closed : every (GhostNGram.checkLocal c3789M c3789S 1) c3789tr.values = true := by
  decide +kernel
theorem c3789t_closed : every (GhostNGram.checkLocal c3789M c3789S 1) c3789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3789tl c3789tr (by decide +kernel) c3789tl_closed c3789tr_closed
noncomputable def c3789 : VerifiedNonhalting4 := ⟨c3789M,
  GhostNGram.check_neverHalts c3789M c3789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3789t_closed)⟩
noncomputable def c3790M : Machine 4 := unpackMachine4 16558709217
noncomputable def c3790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c3790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3790tl c3790tr
noncomputable def c3790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3790t⟩
theorem c3790tl_closed : every (GhostNGram.checkLocal c3790M c3790S 1) c3790tl.values = true := by
  decide +kernel
theorem c3790tr_closed : every (GhostNGram.checkLocal c3790M c3790S 1) c3790tr.values = true := by
  decide +kernel
theorem c3790t_closed : every (GhostNGram.checkLocal c3790M c3790S 1) c3790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3790tl c3790tr (by decide +kernel) c3790tl_closed c3790tr_closed
noncomputable def c3790 : VerifiedNonhalting4 := ⟨c3790M,
  GhostNGram.check_neverHalts c3790M c3790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3790t_closed)⟩
noncomputable def c3791M : Machine 4 := unpackMachine4 16558717217
noncomputable def c3791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cccfef3fbc3ff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c3791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3791t⟩
theorem c3791t_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791t.values = true := by
  decide +kernel
noncomputable def c3791 : VerifiedNonhalting4 := ⟨c3791M,
  GhostNGram.check_neverHalts c3791M c3791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3791t_closed)⟩
noncomputable def c3792M : Machine 4 := unpackMachine4 16559365337
noncomputable def c3792tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001490ca0405bc9f2d64000af96a97005b80f2d642df20000a04b7c9e4f9342df2f93e4d0b7c8007914000000006000006a9218000012d524500029e5aa5c
noncomputable def c3792tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16f2d5331c055cb548cbbe5b27c9fa80558000483016e000329c0028009bae000baa46eb8002800058e2df2f969b46f928000382000baa4963af9680f27ea
noncomputable def c3792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789366286033) c3792tl c3792tr
noncomputable def c3792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f2d1e5a96a9aa4a4f900f27c9e793c0038000), (unpackWindows 4 3 5 0x2df202dc0028000), c3792t⟩
theorem c3792tl_closed : every (GhostNGram.checkLocal c3792M c3792S 2) c3792tl.values = true := by
  decide +kernel
theorem c3792tr_closed : every (GhostNGram.checkLocal c3792M c3792S 2) c3792tr.values = true := by
  decide +kernel
theorem c3792t_closed : every (GhostNGram.checkLocal c3792M c3792S 2) c3792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789366286033) c3792tl c3792tr (by decide +kernel) c3792tl_closed c3792tr_closed
noncomputable def c3792 : VerifiedNonhalting4 := ⟨c3792M,
  GhostNGram.check_neverHalts c3792M c3792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3792t_closed)⟩
noncomputable def c3793M : Machine 4 := unpackMachine4 16559365397
noncomputable def c3793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cf1f3c7c3100c0cccf3300f1
noncomputable def c3793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc33f0f8cfef3fbc3f
noncomputable def c3793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3793tl c3793tr
noncomputable def c3793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3793t⟩
theorem c3793tl_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793tl.values = true := by
  decide +kernel
theorem c3793tr_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793tr.values = true := by
  decide +kernel
theorem c3793t_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3793tl c3793tr (by decide +kernel) c3793tl_closed c3793tr_closed
noncomputable def c3793 : VerifiedNonhalting4 := ⟨c3793M,
  GhostNGram.check_neverHalts c3793M c3793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3793t_closed)⟩
noncomputable def c3794M : Machine 4 := unpackMachine4 17837765297
noncomputable def c3794tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023c33f0c03c7c0c00c0330303030c
noncomputable def c3794tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0f8fc2330bcc20f0bfc2
noncomputable def c3794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c3794tll c3794tlr
noncomputable def c3794trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cf333fccfffe33fbcfe3ffb033
noncomputable def c3794trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f3cc3f3cfcfc3f
noncomputable def c3794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3794trl c3794trr
noncomputable def c3794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3794tl c3794tr
noncomputable def c3794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3794t⟩
theorem c3794tll_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794tll.values = true := by
  decide +kernel
theorem c3794tlr_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794tlr.values = true := by
  decide +kernel
theorem c3794tl_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c3794tll c3794tlr (by decide +kernel) c3794tll_closed c3794tlr_closed
theorem c3794trl_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794trl.values = true := by
  decide +kernel
theorem c3794trr_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794trr.values = true := by
  decide +kernel
theorem c3794tr_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3794trl c3794trr (by decide +kernel) c3794trl_closed c3794trr_closed
theorem c3794t_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3794tl c3794tr (by decide +kernel) c3794tl_closed c3794tr_closed
noncomputable def c3794 : VerifiedNonhalting4 := ⟨c3794M,
  GhostNGram.check_neverHalts c3794M c3794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3794t_closed)⟩
noncomputable def c3795M : Machine 4 := unpackMachine4 17837765337
noncomputable def c3795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fcc3e33fbcfef0300f100c000c3033c02
noncomputable def c3795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3795t⟩
theorem c3795t_closed : every (GhostNGram.checkLocal c3795M c3795S 1) c3795t.values = true := by
  decide +kernel
noncomputable def c3795 : VerifiedNonhalting4 := ⟨c3795M,
  GhostNGram.check_neverHalts c3795M c3795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3795t_closed)⟩
noncomputable def c3796M : Machine 4 := unpackMachine4 17837765377
noncomputable def c3796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3ff3f80fe33f8c3330fbc0200fbc0c00c0c0c03c7c3e
noncomputable def c3796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3796t⟩
theorem c3796t_closed : every (GhostNGram.checkLocal c3796M c3796S 1) c3796t.values = true := by
  decide +kernel
noncomputable def c3796 : VerifiedNonhalting4 := ⟨c3796M,
  GhostNGram.check_neverHalts c3796M c3796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3796t_closed)⟩
noncomputable def c3797M : Machine 4 := unpackMachine4 17837765397
noncomputable def c3797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e030bcc23c08c02f00bf02fc33c0c3c3000c00c033030300f1
noncomputable def c3797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fff3f00fff33f3ccc3f00ccffefff8cfe3cfbf3ef3fbc33
noncomputable def c3797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3797tl c3797tr
noncomputable def c3797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3797t⟩
theorem c3797tl_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797tl.values = true := by
  decide +kernel
theorem c3797tr_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797tr.values = true := by
  decide +kernel
theorem c3797t_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3797tl c3797tr (by decide +kernel) c3797tl_closed c3797tr_closed
noncomputable def c3797 : VerifiedNonhalting4 := ⟨c3797M,
  GhostNGram.check_neverHalts c3797M c3797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3797t_closed)⟩
noncomputable def c3798M : Machine 4 := unpackMachine4 17837765537
noncomputable def c3798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c3798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfef008c3ef0f8ffe
noncomputable def c3798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3798tl c3798tr
noncomputable def c3798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3798t⟩
theorem c3798tl_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798tl.values = true := by
  decide +kernel
theorem c3798tr_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798tr.values = true := by
  decide +kernel
theorem c3798t_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3798tl c3798tr (by decide +kernel) c3798tl_closed c3798tr_closed
noncomputable def c3798 : VerifiedNonhalting4 := ⟨c3798M,
  GhostNGram.check_neverHalts c3798M c3798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3798t_closed)⟩
noncomputable def c3799M : Machine 4 := unpackMachine4 17837765577
noncomputable def c3799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfef0cfc0230fbc3c00c0c3c03c40fe
noncomputable def c3799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3799t⟩
theorem c3799t_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799t.values = true := by
  decide +kernel
noncomputable def c3799 : VerifiedNonhalting4 := ⟨c3799M,
  GhostNGram.check_neverHalts c3799M c3799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3799t_closed)⟩
noncomputable def c3800M : Machine 4 := unpackMachine4 17837765597
noncomputable def c3800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffcfef0cc0fff0fbc0230fbc3c00c0c3c03c4cfe
noncomputable def c3800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3800t⟩
theorem c3800t_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800t.values = true := by
  decide +kernel
noncomputable def c3800 : VerifiedNonhalting4 := ⟨c3800M,
  GhostNGram.check_neverHalts c3800M c3800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3800t_closed)⟩
noncomputable def c3801M : Machine 4 := unpackMachine4 17838621217
noncomputable def c3801tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4b546152df2000e4740003df26150000f930a040006a8c2810001a7c9854058cb4f7c801623969f40058bdef7c800000000602f9380001800163a7bdf200000003281
noncomputable def c3801tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x156000120c05b8000ca7000af7ca2c8002e9f28b2000b2d522c8b7c8000382000a00016380028e5aa5d000ba7be514002cb4f945016e01cb5940028009bae
noncomputable def c3801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736033093) c3801tl c3801tr
noncomputable def c3801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x72d4b54d3e4f7c80394b4fd3def7bc0018000), (unpackWindows 4 3 5 0x2df202dc0028000), c3801t⟩
theorem c3801tl_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801tl.values = true := by
  decide +kernel
theorem c3801tr_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801tr.values = true := by
  decide +kernel
theorem c3801t_closed : every (GhostNGram.checkLocal c3801M c3801S 2) c3801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736033093) c3801tl c3801tr (by decide +kernel) c3801tl_closed c3801tr_closed
noncomputable def c3801 : VerifiedNonhalting4 := ⟨c3801M,
  GhostNGram.check_neverHalts c3801M c3801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3801t_closed)⟩
noncomputable def c3802M : Machine 4 := unpackMachine4 17838629217
noncomputable def c3802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcf8c3ef0f833e3337ccd00c3c3003c7c32
noncomputable def c3802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3802tl c3802tr
noncomputable def c3802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3802t⟩
theorem c3802tl_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802tl.values = true := by
  decide +kernel
theorem c3802tr_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802tr.values = true := by
  decide +kernel
theorem c3802t_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3802tl c3802tr (by decide +kernel) c3802tl_closed c3802tr_closed
noncomputable def c3802 : VerifiedNonhalting4 := ⟨c3802M,
  GhostNGram.check_neverHalts c3802M c3802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3802t_closed)⟩
noncomputable def c3803M : Machine 4 := unpackMachine4 17838701217
noncomputable def c3803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c3803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c3803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3803tl c3803tr
noncomputable def c3803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3803t⟩
theorem c3803tl_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tl.values = true := by
  decide +kernel
theorem c3803tr_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tr.values = true := by
  decide +kernel
theorem c3803t_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3803tl c3803tr (by decide +kernel) c3803tl_closed c3803tr_closed
noncomputable def c3803 : VerifiedNonhalting4 := ⟨c3803M,
  GhostNGram.check_neverHalts c3803M c3803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3803t_closed)⟩
noncomputable def c3804M : Machine 4 := unpackMachine4 17838709217
noncomputable def c3804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc3230f8cfd00c3c3003c7cfd
noncomputable def c3804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3804tl c3804tr
noncomputable def c3804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3804t⟩
theorem c3804tl_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804tl.values = true := by
  decide +kernel
theorem c3804tr_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804tr.values = true := by
  decide +kernel
theorem c3804t_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3804tl c3804tr (by decide +kernel) c3804tl_closed c3804tr_closed
noncomputable def c3804 : VerifiedNonhalting4 := ⟨c3804M,
  GhostNGram.check_neverHalts c3804M c3804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3804t_closed)⟩
noncomputable def c3805M : Machine 4 := unpackMachine4 17838717217
noncomputable def c3805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3ff30fbcfdf0c80f100c3c3033f4cfe
noncomputable def c3805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3805t⟩
theorem c3805t_closed : every (GhostNGram.checkLocal c3805M c3805S 1) c3805t.values = true := by
  decide +kernel
noncomputable def c3805 : VerifiedNonhalting4 := ⟨c3805M,
  GhostNGram.check_neverHalts c3805M c3805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3805t_closed)⟩
noncomputable def c3806M : Machine 4 := unpackMachine4 17839365337
noncomputable def c3806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbf32f3c80f13f33fccf0c8ccc3c33f0cf0300300030c0c0c33ccc
noncomputable def c3806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ffffbcfe3ffbf3ef0f8f3e33fbc33
noncomputable def c3806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3806tl c3806tr
noncomputable def c3806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3806t⟩
theorem c3806tl_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806tl.values = true := by
  decide +kernel
theorem c3806tr_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806tr.values = true := by
  decide +kernel
theorem c3806t_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3806tl c3806tr (by decide +kernel) c3806tl_closed c3806tr_closed
noncomputable def c3806 : VerifiedNonhalting4 := ⟨c3806M,
  GhostNGram.check_neverHalts c3806M c3806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3806t_closed)⟩
noncomputable def c3807M : Machine 4 := unpackMachine4 17839365377
noncomputable def c3807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbc3e0cf8f3e03c7c3200c0cccf330c3e
noncomputable def c3807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffffbc33f3f83fe3ff8cf3
noncomputable def c3807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3807tl c3807tr
noncomputable def c3807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3807t⟩
theorem c3807tl_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807tl.values = true := by
  decide +kernel
theorem c3807tr_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807tr.values = true := by
  decide +kernel
theorem c3807t_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3807tl c3807tr (by decide +kernel) c3807tl_closed c3807tr_closed
noncomputable def c3807 : VerifiedNonhalting4 := ⟨c3807M,
  GhostNGram.check_neverHalts c3807M c3807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3807t_closed)⟩
noncomputable def c3808M : Machine 4 := unpackMachine4 17839365397
noncomputable def c3808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff33ccc00c03f033303cc
noncomputable def c3808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ff2ffc8cf2f0cbf3203cbcf2
noncomputable def c3808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3808tll c3808tlr
noncomputable def c3808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfffef0cfcfe3cfbf3e33f8ffe
noncomputable def c3808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33ff3cfff3f0fcf3f
noncomputable def c3808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3808trl c3808trr
noncomputable def c3808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3808tl c3808tr
noncomputable def c3808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3808t⟩
theorem c3808tll_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tll.values = true := by
  decide +kernel
theorem c3808tlr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tlr.values = true := by
  decide +kernel
theorem c3808tl_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3808tll c3808tlr (by decide +kernel) c3808tll_closed c3808tlr_closed
theorem c3808trl_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808trl.values = true := by
  decide +kernel
theorem c3808trr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808trr.values = true := by
  decide +kernel
theorem c3808tr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3808trl c3808trr (by decide +kernel) c3808trl_closed c3808trr_closed
theorem c3808t_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3808tl c3808tr (by decide +kernel) c3808tl_closed c3808tr_closed
noncomputable def c3808 : VerifiedNonhalting4 := ⟨c3808M,
  GhostNGram.check_neverHalts c3808M c3808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3808t_closed)⟩
noncomputable def c3809M : Machine 4 := unpackMachine4 17839365537
noncomputable def c3809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c3809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c3809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3809tl c3809tr
noncomputable def c3809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3809t⟩
theorem c3809tl_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tl.values = true := by
  decide +kernel
theorem c3809tr_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tr.values = true := by
  decide +kernel
theorem c3809t_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3809tl c3809tr (by decide +kernel) c3809tl_closed c3809tr_closed
noncomputable def c3809 : VerifiedNonhalting4 := ⟨c3809M,
  GhostNGram.check_neverHalts c3809M c3809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3809t_closed)⟩
noncomputable def c3810M : Machine 4 := unpackMachine4 17839365577
noncomputable def c3810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfe30fbc3e03c403033f3cfcf0cbcfe
noncomputable def c3810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3810t⟩
theorem c3810t_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810t.values = true := by
  decide +kernel
noncomputable def c3810 : VerifiedNonhalting4 := ⟨c3810M,
  GhostNGram.check_neverHalts c3810M c3810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3810t_closed)⟩
noncomputable def c3811M : Machine 4 := unpackMachine4 17839365597
noncomputable def c3811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff3fbc330fffc3230fbcfc00c0cfc03c4cfe
noncomputable def c3811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3811t⟩
theorem c3811t_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811t.values = true := by
  decide +kernel
noncomputable def c3811 : VerifiedNonhalting4 := ⟨c3811M,
  GhostNGram.check_neverHalts c3811M c3811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3811t_closed)⟩
noncomputable def c3812M : Machine 4 := unpackMachine4 21676853257
noncomputable def c3812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c03730d3cc0ccc00c0c300cc0fcc
noncomputable def c3812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fff3f3ffbc3330f8f3e33fbf33
noncomputable def c3812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3812tl c3812tr
noncomputable def c3812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3812t⟩
theorem c3812tl_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812tl.values = true := by
  decide +kernel
theorem c3812tr_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812tr.values = true := by
  decide +kernel
theorem c3812t_closed : every (GhostNGram.checkLocal c3812M c3812S 1) c3812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3812tl c3812tr (by decide +kernel) c3812tl_closed c3812tr_closed
noncomputable def c3812 : VerifiedNonhalting4 := ⟨c3812M,
  GhostNGram.check_neverHalts c3812M c3812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3812t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
