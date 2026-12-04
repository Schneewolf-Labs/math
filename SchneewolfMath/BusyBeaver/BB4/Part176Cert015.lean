import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1176M : Machine 4 := unpackMachine4 25448237217
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc3ffe00fcc303e3ff37f0320cff8fccd3c337f0cd003c40030fc0c0f03103fc4f3cd
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0fffff3fc3cff3f3fc3f3f3ccfff33f033fc03ff
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13119) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13119) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 7720277397
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1470ca04a92800399d2a72a82a13005480002810000000ca053968150bb84e5b0542ee00003a8e180000000006012538000180000aa83a890a92800a84c
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1399c15055f01530541d9c054815071700010751c5d399815055f000aea39238a9caa0e6d2015307532e4a928000382000a0001239259800050f
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729249053109) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x83a905400a83a8e541ca8280050000), (unpackWindows 5 3 5 0x1539015254940028000), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729249053109) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 7720277537
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccf3fc3c3ccf3f03cfffc0f03c3f0f3f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc00ff0
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c4fffcffff00ffc3cff3f3fc0fff003fc3f3f3fcfcfc3f3ff3c0c3f0f0fc0f3f033fc
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffccbfc32fcccbfffdfcff4fffdfc0cbfcfdfc3f4fcfd03fc4f3313fcc400f13c3f4f3fd
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcfff33ff3cfffc3ffc0ffcc3ff0cf0fff83c3e0cffbfff2ff3cbf3f20c0fbf00f
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 7720277597
noncomputable def c1179tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a4a002a332edb800a8ccbb6ea8baad0a9bbaaeab4bb6eeabaad0002aa2eaa4000aeabaa91b7380001800000000060125380001800000eab8600a9baa2eab4
noncomputable def c1179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b76c5d5bb901535756ee5b768151bb901531756ee5376c5d5bb9bb6e000e675b768000ba90000000ca0400055c32812a4a000e6753768151bb9
noncomputable def c1179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c1179tll c1179tlr
noncomputable def c1179trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2edbbaae6d64966000143ca9baa2e6d6bb6ea8b9b58a9bbaae6d6000a0001238002baae48e6ddb5756ee4a928000382bb6e0000e0aedb800a6c6
noncomputable def c1179trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1376d5d575f6ddb5755d7d376c5d575f6ddb1755d7c054d5d575f4dda0545d7db76815175f01520545c5c00045d571700015755c5c054c5d575f
noncomputable def c1179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1888040781071) c1179trl c1179trr
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337569663929) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x157562ea8151755ca8b80050000), (unpackWindows 8 3 5 0xbb6e54ddb76a6ed015254940028000), c1179t⟩
theorem c1179tll_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tll.values = true := by
  decide +kernel
theorem c1179tlr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tlr.values = true := by
  decide +kernel
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c1179tll c1179tlr (by decide +kernel) c1179tll_closed c1179tlr_closed
theorem c1179trl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trl.values = true := by
  decide +kernel
theorem c1179trr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trr.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1888040781071) c1179trl c1179trr (by decide +kernel) c1179trl_closed c1179trr_closed
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337569663929) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 11944277217
noncomputable def c1180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8003003ccfdf3f7c3100c3c3003c7c32
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1180t⟩
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  decide +kernel
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 20520277297
noncomputable def c1181tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0ccfc330fff003fc03ff0fffc033f03cfc0f0f0000c3f030fc3c3f3f0
noncomputable def c1181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd3cff4f0fd003c40ff1fc3f4ffccfff300fcc3cf33f3cc0ff30f031
noncomputable def c1181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1181tll c1181tlr
noncomputable def c1181trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0ff3c3fff03f0fffbc03f303fff0320c0f8fffd03ff43ffdffff433fe
noncomputable def c1181trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffffffff33fffcfff0fffcf3fffcfffc3ff00ffcc3ff0cffc0fff
noncomputable def c1181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c1181trl c1181trr
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1181t⟩
theorem c1181tll_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tll.values = true := by
  decide +kernel
theorem c1181tlr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tlr.values = true := by
  decide +kernel
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1181tll c1181tlr (by decide +kernel) c1181tll_closed c1181tlr_closed
theorem c1181trl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trl.values = true := by
  decide +kernel
theorem c1181trr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trr.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c1181trl c1181trr (by decide +kernel) c1181trl_closed c1181trr_closed
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 20520277337
noncomputable def c1182tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cfc0300c0c0c033fff000030f00cff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffccfcf30ffccff333f0cc3f330f3ccffc303f0c3fc30f30cff030330cfcc30f0cc
noncomputable def c1182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c1182tll c1182tlr
noncomputable def c1182trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f332fc0cbfc323fff4f3fdfcff7fffd3f3f4f0fdfc3f4ff313f0c4f331003c7fcfd
noncomputable def c1182trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcffffffffc3fff33fffcfffcfffc0fc303e0f0fbf3f2fc3cbfcf2fffcbfc3f
noncomputable def c1182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c1182trl c1182trr
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1182t⟩
theorem c1182tll_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tll.values = true := by
  decide +kernel
theorem c1182tlr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tlr.values = true := by
  decide +kernel
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c1182tll c1182tlr (by decide +kernel) c1182tll_closed c1182tlr_closed
theorem c1182trl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trl.values = true := by
  decide +kernel
theorem c1182trr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trr.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c1182trl c1182trr (by decide +kernel) c1182trl_closed c1182trr_closed
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 20520277377
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7ccc00c3c303333c31
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcf3efcfbc3ef3f7c3230f833e
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 20520277537
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffc3c0c43ffcfcff00ffc3fff3f0fc0cff00ff0000c3f0303c3f0f3fc
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ffffffff03f0cff83ffefc3fcfffdfc0cbf0fd03fc4f0fd3cff4303e
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 20520277557
noncomputable def c1185tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc3cff3f3fc03ff3f0fc000c3f0303c3f033fc
noncomputable def c1185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff7f0fd0cff40ff1ffff0f031003c4f0fd
noncomputable def c1185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1185tll c1185tlr
noncomputable def c1185trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff8303e0cffbfffd03ff43ffd3fff7f032
noncomputable def c1185trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf3ff3c3fff0ff0cffff3ff
noncomputable def c1185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c1185trl c1185trr
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1185t⟩
theorem c1185tll_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tll.values = true := by
  decide +kernel
theorem c1185tlr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tlr.values = true := by
  decide +kernel
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1185tll c1185tlr (by decide +kernel) c1185tll_closed c1185tlr_closed
theorem c1185trl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185trl.values = true := by
  decide +kernel
theorem c1185trr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185trr.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c1185trl c1185trr (by decide +kernel) c1185trl_closed c1185trr_closed
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 20520277577
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbc3230f8ffe33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 23656277217
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fccfe30f80fef3fbcfdf0f4cfd03c4030f0c3c3130f7c32
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 24296277217
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 24488277217
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd0ff40f100c3c30f0c40fd
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cc3ff0fccff
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 24552277217
noncomputable def c1190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f130f7c3100c0c30f0c00f1
noncomputable def c1190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f8c3e03fb03233f7cfd3ff7c32
noncomputable def c1190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1190tll c1190tlr
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fff0cc3fcf0f3fef00c3c33f0c0ff
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1190t⟩
theorem c1190tll_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tll.values = true := by
  decide +kernel
theorem c1190tlr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tlr.values = true := by
  decide +kernel
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1190tll c1190tlr (by decide +kernel) c1190tll_closed c1190tlr_closed
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 24744277217
noncomputable def c1191tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5df6fabf35577dc6afcd50156fabee84055c6afba15df6d8bf35400000032810000f40ca0400055e818000000000601653800018001560000a04ab2800399d
noncomputable def c1191tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1659800068f015606c5e5cabbd5f5dbe2aefd8d76f80003eaf403000a0001638002d5e858e5df75ec735577df7b1cd52aca0000e08abbc5f5dbe
noncomputable def c1191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1614311791829) c1191tll c1191tlr
noncomputable def c1191trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbef31ef7b1efbcd7bdec7bef2d8f7b1efbcbebdec7bef31af7b1efbcc5f5ebfbef357d7afc002c6afaaf000157d5e5c002b62faafbef206c7afefbcf635ebf
noncomputable def c1191trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabbd7b1aef2aefdec6bbd77dd7bd8e75df7def639cabbc7b1aef5df6faf639d77dc6bd8e72aca003633c055f6357df5df6d8f639d77dc7bd8e7
noncomputable def c1191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3280541048519) c1191trl c1191trr
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73357207) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1def6bdec7bd8d7afaf5b1ef635abeb17d7bd8d7b18f6206c6357beaf6c5e0036af40000), (unpackWindows 6 3 5 0x177d9577015655940028000), c1191t⟩
theorem c1191tll_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tll.values = true := by
  decide +kernel
theorem c1191tlr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tlr.values = true := by
  decide +kernel
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1614311791829) c1191tll c1191tlr (by decide +kernel) c1191tll_closed c1191tlr_closed
theorem c1191trl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191trl.values = true := by
  decide +kernel
theorem c1191trr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191trr.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3280541048519) c1191trl c1191trr (by decide +kernel) c1191trl_closed c1191trr_closed
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73357207) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 24872277217
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c4cfdf3f4ff000c3c3033c3c31
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0cc8c3e0f0ccff
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 25128277217
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3ffc32f3f4ffd03c4030f0c3c3133f4c3e
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 25192277217
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfdfff7c3203c7c3d00c3c30f0c4cfd
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 25384277217
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c8303efc3f4f3fd3fff400f103fc40ff0000c3f0303c0c4f0fd
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffff0ff0cffff03f0fff80ff33c3fcf3ff
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 25448277217
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f7ffd03c43f100c3c30f0c7c3d
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33f8ffef0cccff
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 2600293297
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f103c70f100c4fccff33c310f30cccf3300f000c3c30c3c33cc
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cff3f8c3e33fb00f30c8cfdf3f403d3fc7ff1f0f7c32
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 3880293297
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7fcc30c73cc00c3c300f30fcc
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc3e033fc32c3c4cfdf3f403e
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 7720293297
noncomputable def c1199tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccfccc003f000f303330000c3f03000cc0f330
noncomputable def c1199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf1fc3c40cf13f3c400f1fcf30f031fc0c4f0f1
noncomputable def c1199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1199tll c1199tlr
noncomputable def c1199trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03eff3f7f0320c0f83cfd3c3f7f0fd033f4fcfd
noncomputable def c1199trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf333c0ccf3333cc0cffccf833fe0033fc0cf
noncomputable def c1199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1199trl c1199trr
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1199t⟩
theorem c1199tll_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tll.values = true := by
  decide +kernel
theorem c1199tlr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tlr.values = true := by
  decide +kernel
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1199tll c1199tlr (by decide +kernel) c1199tll_closed c1199tlr_closed
theorem c1199trl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199trl.values = true := by
  decide +kernel
theorem c1199trr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199trr.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1199trl c1199trr (by decide +kernel) c1199trl_closed c1199trr_closed
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 10280293297
noncomputable def c1200tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330ff0ffc3cf000c3c3033c03f0
noncomputable def c1200tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f1f0f7c310f30fccff300f1
noncomputable def c1200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1200tll c1200tlr
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00f33f8ffe033ff320cc8f3230c83fd3ff7ffdf0c8c3e
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1200t⟩
theorem c1200tll_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tll.values = true := by
  decide +kernel
theorem c1200tlr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tlr.values = true := by
  decide +kernel
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1200tll c1200tlr (by decide +kernel) c1200tll_closed c1200tlr_closed
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 15400293297
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4fccff30c31c3303cc00c3c3003333cc
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30f803f03ffcfdc3c4c3d33f7c32
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 16680293297
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30f80fff3f70f133f7c32f0c4fccff303cc00c3c30cf300f1
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 20520293297
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1f0c40f13f33ccc0f33fccffc03f03fc0cf000c3c30f3c0ccc
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fcffec0ff0ff30fbffdf0c83fd33f7cfd3ff4cfe
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 21800293297
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f1f0c40f133c43cc3f30ccc00c3c30f333fcc
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff33fbcfec0ffc3230f8cfdffc7c3df3f7c3e
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 1320293397
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc43ff1fcf30f031003c7c3f00cf3003f0000c3f03030fc0f3cc
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc3fff0ffcff80f0f0fc3c303e0cffbf0fdfffc4f0fdfc0c8f3fe
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 2600293397
noncomputable def c1206tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf3330cc000c3f0300c33033cc
noncomputable def c1206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f7c3f13c0f703f1003c700f100fc4c3f1
noncomputable def c1206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1206tll c1206tlr
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc3f3f0f3fc3fcf0fc3c3ccf0f0fc3fc30fc0c3cc30fcc3fbf0320c0f830fe00c3c0f0f
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1206t⟩
theorem c1206tll_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tll.values = true := by
  decide +kernel
theorem c1206tlr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tlr.values = true := by
  decide +kernel
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1206tll c1206tlr (by decide +kernel) c1206tll_closed c1206tlr_closed
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 3880293397
noncomputable def c1207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf33f3cc0cf3030cccc33333ccf0fc303f030fc3f030000c0303000fc0300c
noncomputable def c1207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fd3c3f7fff1cffc4fff1003f4cff1f3fc40ff1003c700f1c3fc43ff1
noncomputable def c1207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1207tll c1207tlr
noncomputable def c1207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fefcff833fef0fc8303eccff803f2c0fc800f2000cbf032c03c8c3f2
noncomputable def c1207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0fffc3c3f0f33c3fcf0fcfc3fc30f03c3f030fc003c030f30c3f0f0f
noncomputable def c1207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1207trl c1207trr
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1207t⟩
theorem c1207tll_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tll.values = true := by
  decide +kernel
theorem c1207tlr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tlr.values = true := by
  decide +kernel
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1207tll c1207tlr (by decide +kernel) c1207tll_closed c1207tlr_closed
theorem c1207trl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207trl.values = true := by
  decide +kernel
theorem c1207trr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207trr.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1207trl c1207trr (by decide +kernel) c1207trl_closed c1207trr_closed
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 10280293397
noncomputable def c1208tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00fcc3ff30fc3c03330000c3f030ff0c3f330
noncomputable def c1208tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccffc33f0ccff333fc0cfcfc3fff0fc033f30c
noncomputable def c1208tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c1208tlll c1208tllr
noncomputable def c1208tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3331fc0c4fc31ff0c7ffccfcf303fcc3ff30f031
noncomputable def c1208tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f40ff13c3f7ff31fccc43f313fcc400f1
noncomputable def c1208tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1208tlrl c1208tlrr
noncomputable def c1208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1208tll c1208tlr
noncomputable def c1208trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc32ffff7f032030cbf3fd3f3f7fcfd3cff4fffd
noncomputable def c1208trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff23cfcbf3f23ffc8fcf2ffcc8f0f2fc3cbfcf2
noncomputable def c1208trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1208trll c1208trlr
noncomputable def c1208trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00fff0f833fe0fff83c3e3c0fbf03e030f8fc3e
noncomputable def c1208trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3c3f0f3fc3ff30f3f03ffc0f3cc3c0f0f
noncomputable def c1208trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c1208trrl c1208trrr
noncomputable def c1208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1208trl c1208trr
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1208t⟩
theorem c1208tlll_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tlll.values = true := by
  decide +kernel
theorem c1208tllr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tllr.values = true := by
  decide +kernel
theorem c1208tll_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c1208tlll c1208tllr (by decide +kernel) c1208tlll_closed c1208tllr_closed
theorem c1208tlrl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tlrl.values = true := by
  decide +kernel
theorem c1208tlrr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tlrr.values = true := by
  decide +kernel
theorem c1208tlr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1208tlrl c1208tlrr (by decide +kernel) c1208tlrl_closed c1208tlrr_closed
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1208tll c1208tlr (by decide +kernel) c1208tll_closed c1208tlr_closed
theorem c1208trll_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trll.values = true := by
  decide +kernel
theorem c1208trlr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trlr.values = true := by
  decide +kernel
theorem c1208trl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1208trll c1208trlr (by decide +kernel) c1208trll_closed c1208trlr_closed
theorem c1208trrl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trrl.values = true := by
  decide +kernel
theorem c1208trrr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trrr.values = true := by
  decide +kernel
theorem c1208trr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c1208trrl c1208trrr (by decide +kernel) c1208trrl_closed c1208trrr_closed
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1208trl c1208trr (by decide +kernel) c1208trl_closed c1208trr_closed
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 15400293397
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f10cfc4f3f13c3c7f031003c7f0f1fcf3033cc3cf30f0cc000c3f030fc330f031
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfcf33ffccfc3f3ffc3fbf03e3c3fbf0323c3f7f0fd0c0f8333f
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 16680293397
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c8f0f23c3f4f031003c7f0fd3cf33f0cc0cf33f00c000c3f0303c333f3cc
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fffcfc0f3f3ccfff33f0fcfcf03ffc0fff3f20cfc8f3f20c0f8333f
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 2600293497
noncomputable def c1211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0ff0ffc0cfcf3c03f000c3c3033c33f0
noncomputable def c1211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c0c7c31cff0ffcfff00f1
noncomputable def c1211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1211tll c1211tlr
noncomputable def c1211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3fd3ff7ffd33f7cfdc0f7c3dc3f43fd
noncomputable def c1211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3ffbffe30f8cfef3fbc0f
noncomputable def c1211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1211trl c1211trr
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1211t⟩
theorem c1211tll_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tll.values = true := by
  decide +kernel
theorem c1211tlr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tlr.values = true := by
  decide +kernel
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1211tll c1211tlr (by decide +kernel) c1211tll_closed c1211tlr_closed
theorem c1211trl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211trl.values = true := by
  decide +kernel
theorem c1211trr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211trr.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1211trl c1211trr (by decide +kernel) c1211trl_closed c1211trr_closed
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 3880293497
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7ffc30c73fc00c3c300ff0ffc
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc3e333fc32c3c4cfdf3f703e
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 9000293497
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x548e107ad01530841eb4000416328101520000a0400000032812a4a000e6740548073694000a382ea90000420b1800000000060125380001800001082da50002c20faa4
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16b08420fca96800384f001a38420bc006c21082f016a38420fc002800048e000b082d238002c2105d5000108416d40028e105d52a4a0000e0805a807082f
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683256245) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x21080e1000e1082c0018000), (unpackWindows 4 3 5 0x15254940028000), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683256245) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 10280293497
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4ffc00c3c300ff3ffc
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3cfbf3e333fc3ef3f7c3230f833e
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 15400293497
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff3cfc00c3c3033f03fc
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc32f0f4cfdf3f4c3e
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 16680293497
noncomputable def c1216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fbcfdf0cbc3e03c7ffcf0c43fc00c3c303ff0cfd
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1216t⟩
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  decide +kernel
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 20520293497
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3233f7cfd30fbffcf0c43fc00c3c303ff00f1
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 21800293497
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f40f1fff3c310fc7cfc0ff03f000c3c3033f0ffc
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc3e33fbffd0ff4ffdf0c8ffe
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 23080293497
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fef0c8c3e3ff8cfdf0c40f13ff0030f0c03fcfff3cfd
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 2600293597
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a4a000ea740004d7b281000155ede540000003281000a3aaf78005480002810001b78ca040004e6bdc0000bb9cee90002af73ba4015201d5a500000000180494e00006000002f6f180000b39cee900006e6bdc0
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28eadc27000139de05c0006e77817000b39ad3b8002800048e000abdbd238002ee6b4ee0020bdcd7740084e735dd0021b9cd77405c00755b50153b9ce6b4054af739ad015355ee6f4a928000382
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22765058477) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x155ec03aaf73dce739cd7b78eabdcd739ac0018000), (unpackWindows 4 3 5 0x15254940028000), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22765058477) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 9000293597
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4d767950001a78ca040004f302810000000ca0405eb7535e401520000a0400059e3281000add4f2900548075694000abb4f2900002ecf1800000000060125380001800000dd3c60005eaed35e4
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb69aeddc002ea6bb770001a9e605c002ea79ec2000169e605c0028eadd27000add3d238002800048e000abb3d238054d5ba9bd2a4a000ea74054cd769bd2a4a0000e08002da79ec2
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89892757) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2add6a79b4f335d803ab7535da6dd3d7678eadd4d769ac0018000), (unpackWindows 4 3 5 0x15254940028000), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89892757) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 10280293597
noncomputable def c1222tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffcffff3f3fc0cff0f3fc0fff03ff03c3f033f0000c3f03003fc3f0fc
noncomputable def c1222tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f4f3fdfffc7f03d3c3f40ff10ffc4f3f1003c433f1fcfc4fff1
noncomputable def c1222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1222tll c1222tlr
noncomputable def c1222trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fbf0fe0fcf8ff3effcf80f320c0fbfffd03ff4fffdfc0c80f3e
noncomputable def c1222trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcffcf3c0fcf0ff3ffffe0cf3c3ffe3cffbf3fe3fff8f3cf
noncomputable def c1222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1222trl c1222trr
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1222t⟩
theorem c1222tll_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tll.values = true := by
  decide +kernel
theorem c1222tlr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tlr.values = true := by
  decide +kernel
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1222tll c1222tlr (by decide +kernel) c1222tll_closed c1222tlr_closed
theorem c1222trl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222trl.values = true := by
  decide +kernel
theorem c1222trr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222trr.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1222trl c1222trr (by decide +kernel) c1222trl_closed c1222trr_closed
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 14120293597
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff0c0fbf0fdfc0c80fff003c7f3fc3c0c433fc000c3f0303cff0f0fd
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 16680293597
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fd3c0c400f13c3f4f3fc000c3f0300cff3f3fc
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3fe0c0f833fe3cff80fff
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 21800293597
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa928003a9d00013bc4a0400055b97950001978ca0405480002810000000ca040002ef1281000b35aefb0002b733ba4000ab5aefb0000372f180000000006012538000180015201d5a50002e66bbec
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x199de25c0028eadca70000b5de25c002cd77dc6000b99df7180004d77897000adcbd238a928000382000a000123805de66b5dd0176b5ad77405dcd6b5dd0176dccd774002ad77dc6
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22772685245) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x55b9ccef35dd6bb80756e66dcbc756e66b9ad6b5ac0018000), (unpackWindows 4 3 5 0x15254940028000), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22772685245) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 40301217
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffe30f8cfefff43fd3ff7c3233f43f1f0f7c3100c3c3003c7cfd
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 40309217
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefffbc3230f83fe03c4cfd00c3c30f0c7cfd
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 1320317237
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef3f7c320f3f0f1f0c40f10330030f0c000cc330cfd
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 1320317277
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c70cc00c3c300330c31
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc3ef3f7c3200f83cf
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 1320317297
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3c00ff0c8c3e0f3ccfd03c70f1c330030f0c00ccf0c7cfd
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 1320317337
noncomputable def c1231tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x60dd574c2a583755d312b4baaeab02a58000dd1169600037444ad201baac00003aaeab0000000006012538000180015201baac0054baaeab0
noncomputable def c1231tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28dd59a52a56375669400055d52812a4a000e275692800389d01520000a052b4800028100195755d30a9655d574c5a595755d300000003281
noncomputable def c1231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1552108312396) c1231tll c1231tlr
noncomputable def c1231trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16928000382000a0001238054d5d55b94ad357556e4a9280003824ad2000d6e40548dd55b9000b5756694a95d5d59a55a5757566952b48dd55b9
noncomputable def c1231trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ad2eacd8bd2b480716170000eacd85c054bab362f2a56eab9359695baae4d62a5601b9359695806e4d6000aeab93580548071617
noncomputable def c1231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551959590030) c1231trl c1231trr
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551974095269) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aea8dd5755c01b80018000), (unpackWindows 8 3 5 0x5a5654ad2b480a95a4a54940028000), c1231t⟩
theorem c1231tll_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tll.values = true := by
  decide +kernel
theorem c1231tlr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tlr.values = true := by
  decide +kernel
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1552108312396) c1231tll c1231tlr (by decide +kernel) c1231tll_closed c1231tlr_closed
theorem c1231trl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trl.values = true := by
  decide +kernel
theorem c1231trr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trr.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551959590030) c1231trl c1231trr (by decide +kernel) c1231trl_closed c1231trr_closed
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551974095269) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 1320317357
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f10cc4c31f0c4f31c333c0c033000c00c3c30c030031
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cff3cbc3233cbcfdf0f4cfd30c8c3e
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 1320317437
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef3f7c320f3f0f1f0c40f103f0030f0c0c3cc3f0cfd
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 1320317457
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3103c70f103f30fc00c3c3000f0c31
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff3f7c3230fb0cf
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 1320317477
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf30fbcfdf0c83cfc3c7c3103c40fc00c3c30c3f0cfd
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 1320317497
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf103f30fc00c3030f0c3c31
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc3ef3f7c3230f8c0f
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 1320317557
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff133c7cf10fc70fcf0c703c00c3c3003f00f1
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fc3e33fbc3233f7cfd30fbcfe
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 1320317577
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3103c4cfdc3f0cfc00c3c3003f3cfc
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fffe0f3cfcf30f83fe0fc8ff2ffc8ffe
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 2792317217
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c803e33f40fdc3f7cfd00f40f1c3c4c3100c3c30f0c4c3d
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0cfc33f3cf3f0c3c3cf0c0c303fb0fec30ffc3
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 2856317217
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8cfd03f70fdf3f40f1c3c403100c3c30f0c403d
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cfc3ff0c3c3030f0c3cf0c00f
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 3112317217
noncomputable def c1241tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c4ff000c3c3033c3c31
noncomputable def c1241tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fdcff70fdc0f7c3d03f4cfd
noncomputable def c1241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1241tll c1241tlr
noncomputable def c1241trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3fcfbcfefff833e0cc8c3ef0f8f3e
noncomputable def c1241trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf0f0cfc3ff0fccf
noncomputable def c1241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1241trl c1241trr
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1241t⟩
theorem c1241tll_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tll.values = true := by
  decide +kernel
theorem c1241tlr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tlr.values = true := by
  decide +kernel
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1241tll c1241tlr (by decide +kernel) c1241tll_closed c1241tlr_closed
theorem c1241trl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241trl.values = true := by
  decide +kernel
theorem c1241trr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241trr.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1241trl c1241trr (by decide +kernel) c1241trl_closed c1241trr_closed
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 3176317217
noncomputable def c1242tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f703f130fc7c3f1003c700f1000c3f0303c0c403f1
noncomputable def c1242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30c30fecc3f830c3fc3f7f032303f7c0fd3c3f4303e
noncomputable def c1242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1242tll c1242tlr
noncomputable def c1242trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3fc30f03c3f0f0f00c3f030fccf0cf3c3fcf0cc30f
noncomputable def c1242trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfffc3c30cf0fc3f3f0f3fc3f30cf
noncomputable def c1242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249615) c1242trl c1242trr
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13251) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1242t⟩
theorem c1242tll_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tll.values = true := by
  decide +kernel
theorem c1242tlr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlr.values = true := by
  decide +kernel
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1242tll c1242tlr (by decide +kernel) c1242tll_closed c1242tlr_closed
theorem c1242trl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trl.values = true := by
  decide +kernel
theorem c1242trr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trr.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249615) c1242trl c1242trr (by decide +kernel) c1242trl_closed c1242trr_closed
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13251) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 3432317217
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8c3ec3f4cfdf3f703df0f7c3100c3c3003c40fd
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3c3f33fcccf333fbcfef3cfff3
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 3496317217
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8cfd03f70fdf3f40f1c3c703100c3c30f0c703d
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 3688317217
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdf3f70fd33f43fdf0f43f1c0f7c3100c3c3003c40fd
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fff3333c3cf0fcccf3f3cccfef0c8c3e3ff8ff3
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 3880317217
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3d33f7cfdf0c40f100c3c3030c70f1
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f80fec3fb0cf
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 5224317217
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f40f100c3c30f0c70f1
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf000c00f033c3cf
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 5288317217
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7c3100c3c3000c40f1
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f8003003f0cf
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 5352317217
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8c3ef3f70fd33f403230f40f1c3c7c3000c0c30f0c40fd
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cfc3ff0c3c3c3f8003cf0c00f
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 5544317217
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfdf0c40f100c3030f0c30f1
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cf30fbc3e000f0cf
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 5608317217
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f133f7cfdc0c7c3100c3c3000c40f1
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f8003003f0cf
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 5672317217
noncomputable def c1252tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf13fc70f1f0c40f133c7cf03fc3c3000c0c3033c3ff0
noncomputable def c1252tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cbc323ff7ffd00cbcfd0ff70fdf0f40fd33f73fd
noncomputable def c1252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1252tll c1252tlr
noncomputable def c1252trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f0fcfe3cfbf3efffbc3e0cfbf32ccc8f3230fb33e
noncomputable def c1252trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c00f3f0ffc3c03cccf
noncomputable def c1252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c1252trl c1252trr
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1252t⟩
theorem c1252tll_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tll.values = true := by
  decide +kernel
theorem c1252tlr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tlr.values = true := by
  decide +kernel
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1252tll c1252tlr (by decide +kernel) c1252tll_closed c1252tlr_closed
theorem c1252trl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252trl.values = true := by
  decide +kernel
theorem c1252trr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252trr.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c1252trl c1252trr (by decide +kernel) c1252trl_closed c1252trr_closed
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 5928317217
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4cfdf3f7c3100c3c3030c40f1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 5992317217
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c80f100c3c30f0c70f1
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 6184317217
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdffc73f13fc7c3dc3c7c3103c40f000c3c30c3c03f1
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03fcfe30f8cfe00cf0cf
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 6248317217
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f40f100c3c30f0c70f1
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
