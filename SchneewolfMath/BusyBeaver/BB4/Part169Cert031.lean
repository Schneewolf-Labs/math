import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1250M : Machine 4 := unpackMachine4 715901537
noncomputable def c1250tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x39d31f5d16ce0014c7d745b3815d31f5d16ce0c74c7d745b380000174510c01d4d500000b0c0000000000c00c1c9000003003872400000c0000007d745114
noncomputable def c1250tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14b7d745d0e39d00b7d74c15d4c000b7d50e7530002df5438e39f5d16ce0015d00b7d74c14c39f5d16ce1d30e7d745b3830e39f5d16ce0c39d00b7d74c
noncomputable def c1250tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518198498974520) c1250tlll c1250tllr
noncomputable def c1250tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x38e1c00038094c38e0038181d38e3800e0607453070000e025000000003140400004510c50174c38b7d745d0c38e2df5d17438e38b7d745d0014c0038181d
noncomputable def c1250tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x75d75745b74c4575d5d16dd3131d75745b74c4e75d5d16dd3174c75745b74c4c39d5d16dd3100015745b74c4015d5d16dd3114c75745b74c4e39d5d16dd31
noncomputable def c1250tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21710118193) c1250tlrl c1250tlrr
noncomputable def c1250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91320365732212) c1250tll c1250tlr
noncomputable def c1250trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x74c39745b74e4e74c5d16dd3975d31745b74e4530e5d16dd3900531745b74e4574c5d16dd3974c38381874e4c38e0e061d3938e38381874e4c74c5d16dd39
noncomputable def c1250trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x39d30b7d73918014c7d744e4615d30b7d73918c74c2df5ce46000140000303800055d144c0e38e39745b74e4014c0000070238e3800001c08e38e00000e2e
noncomputable def c1250trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 215016214551865) c1250trll c1250trlr
noncomputable def c1250trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x30e75f5d131b8015d7d744c6e14c75f5d131b9d31d7d744c6e0057400e04d88c39d0038136214c38b7d73919d30e00b7ce5e30e3802df3978e39d00381362
noncomputable def c1250trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x39d4c0003560c53070000090338e1c0000240c57530000d58375d75f5d131b8c38e0002ce7e15d75f5d131b8c75d7d744c6e39d75f5d131b8e38e0002ce7e
noncomputable def c1250trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250265554144366) c1250trrl c1250trrr
noncomputable def c1250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518197165280838) c1250trl c1250trr
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91319829929273) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x38002df2df5df5d15d144000b0000c0000), (unpackWindows 24 3 6 0x75d74e75d31d74575d38e74c39d74c74531d00574e75315d4ce38e30e39d30e14c39d74c39d30c74c15d30014c38e1c5307000140000), c1250t⟩
theorem c1250tlll_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tlll.values = true := by
  decide +kernel
theorem c1250tllr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tllr.values = true := by
  decide +kernel
theorem c1250tll_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518198498974520) c1250tlll c1250tllr (by decide +kernel) c1250tlll_closed c1250tllr_closed
theorem c1250tlrl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tlrl.values = true := by
  decide +kernel
theorem c1250tlrr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tlrr.values = true := by
  decide +kernel
theorem c1250tlr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21710118193) c1250tlrl c1250tlrr (by decide +kernel) c1250tlrl_closed c1250tlrr_closed
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91320365732212) c1250tll c1250tlr (by decide +kernel) c1250tll_closed c1250tlr_closed
theorem c1250trll_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trll.values = true := by
  decide +kernel
theorem c1250trlr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trlr.values = true := by
  decide +kernel
theorem c1250trl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 215016214551865) c1250trll c1250trlr (by decide +kernel) c1250trll_closed c1250trlr_closed
theorem c1250trrl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trrl.values = true := by
  decide +kernel
theorem c1250trrr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trrr.values = true := by
  decide +kernel
theorem c1250trr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250265554144366) c1250trrl c1250trrr (by decide +kernel) c1250trrl_closed c1250trrr_closed
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518197165280838) c1250trl c1250trr (by decide +kernel) c1250trl_closed c1250trr_closed
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91319829929273) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 715901557
noncomputable def c1251tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c0f3f0fc3c3ff303c3c0fcf0fccc3fc303ccc3f030000c0f0303f0c0ff30
noncomputable def c1251tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3f3fcfc3c3f0ff3cffcf3f0fc3ccf0fc3cff0f0f03c3ffc3fff0fc0f3f33c
noncomputable def c1251tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1251tlll c1251tllr
noncomputable def c1251tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc037300d000373c31003c4c00d030c43031cc0c7fffcfcff0fffc000c43c31
noncomputable def c1251tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc340f0dccc34c30d0cc34f30dff0373c0d3f034cc0dfc0340c0d0f034030d
noncomputable def c1251tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1251tlrl c1251tlrr
noncomputable def c1251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1251tll c1251tlr
noncomputable def c1251trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3733cd3f3343ccdcf337fccd3c33430cdcc334ff0d0fc373f0dffc37f0cd
noncomputable def c1251trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc8f3323f0c8cc320f0c8c3320c0cbffcd300cb3fcdfcf343fcd3ff34f032
noncomputable def c1251trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1251trll c1251trlr
noncomputable def c1251trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcccf3f33cccccfc33ff0ccf333fc0cf30333c0cc300e0fcc8ff320f03b3c33
noncomputable def c1251trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcff3f3ccfccf3f3cffcf3cf33f3ccf0f3ffccf30f3fc3cffcf3
noncomputable def c1251trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c1251trrl c1251trrr
noncomputable def c1251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1251trl c1251trr
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcfcc3300), c1251t⟩
theorem c1251tlll_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlll.values = true := by
  decide +kernel
theorem c1251tllr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tllr.values = true := by
  decide +kernel
theorem c1251tll_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1251tlll c1251tllr (by decide +kernel) c1251tlll_closed c1251tllr_closed
theorem c1251tlrl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlrl.values = true := by
  decide +kernel
theorem c1251tlrr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlrr.values = true := by
  decide +kernel
theorem c1251tlr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1251tlrl c1251tlrr (by decide +kernel) c1251tlrl_closed c1251tlrr_closed
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1251tll c1251tlr (by decide +kernel) c1251tll_closed c1251tlr_closed
theorem c1251trll_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trll.values = true := by
  decide +kernel
theorem c1251trlr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trlr.values = true := by
  decide +kernel
theorem c1251trl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1251trll c1251trlr (by decide +kernel) c1251trll_closed c1251trlr_closed
theorem c1251trrl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trrl.values = true := by
  decide +kernel
theorem c1251trrr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trrr.values = true := by
  decide +kernel
theorem c1251trr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c1251trrl c1251trrr (by decide +kernel) c1251trrl_closed c1251trrr_closed
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1251trl c1251trr (by decide +kernel) c1251trl_closed c1251trr_closed
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 715901577
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c34030dc0c3400f13f0c7fc31c03c43c31330c7cc31030c400303c0c3f03cc30c73c31
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cf30333c3cff0ce0c038f0ce0c0cff332cccc8f332300c830cdcc33700320cccbc00e
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 1995909217
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbcf13337ccd03c70f100c3030f0c0cf1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3c3bf0e30cc30ec3c8c0ef03b30e
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 3275909217
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0c80f100c3c30c0c70f1
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ffc38c33f0cf30ec3c8c0e0c38f0e
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 4555909217
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f303830ecc38ccdc0c80f100c3c30c3c40f2
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 9675909217
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8ccdf334032c3c400d00c3c3003c700d
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303ff0e30cfc330c3b30e03cb0f23038f0e
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 10955909217
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcc38c33303800ec03830ec0c8ccd00c80f100c3c30c3c40f2
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 14795909217
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f303830ecc38ccdc0c80f100c3c30c3c40f2
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 16075909217
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccdc0c80f100c3c30f0c70f1
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc38c33f0cf30ec3c8c0e0c38f0e
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 17355909217
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f337032f0cb0f100c3c3003c4ccd
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0ccf0e303830ecc3bf0e
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 18635909217
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbccdc0cb0f100c3c3003c4ccd
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0ccf0e303830ecc3bf0e
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 23755909217
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0ce30cf30e303830e03380f200cb032c3c4030f0c00f1333400e
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 1995917217
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3cc330c3cc0ec0cb00e3338ccd0fc73f103c4030f0c00f0c3c4032
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 3275917217
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc0e30cc30fc3c4ccd00c3c3003c7032
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 4555917217
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f3038c33303cccdc0c80f100c3c30c3c40f2
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 8395917217
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8e000e894004c26f7d00000000ca0400052136150013484dec0004bdef7d0000000006014748000180000a3a426a0004cdef7d0
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55007481f000109b120c0003df4483000137d120c002800050e000137be894000426fa2501540000e08aa38000483
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64944677) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe9484c748426f9bdef7bc0018000), (unpackWindows 4 3 5 0x154551c0028000), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64944677) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 16075917217
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfcc33303bc0e0cffccdf3c4ccdc3c4030f0c00f133c7032
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 17355917217
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f337032f0cb0f100c3c3003c4ccd
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f3038c33f0cc33f
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 21195917217
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8e000e894004c66f7d00000000ca040005233615001348cdec0004bdef7d0000000006014748000180000a3a466a0004cdef7d0
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55007489f000119b120c0003df4483000137d120c002800050e000137be894000466fa2501540000e08aa38000483
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64944677) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe948cc748c66f9bdef7bc0018000), (unpackWindows 4 3 5 0x154551c0028000), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64944677) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 22475917217
noncomputable def c1270tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0fcf0ff3c033f03c3c3f0f0000c0f0300c3c03cf0
noncomputable def c1270tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0334fcf1ff3c4c0cd033c43cf13ffc3fff0003c73cf1
noncomputable def c1270tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1270tlll c1270tllr
noncomputable def c1270tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cdf0f34fccdff33403cdf33343ccdcc3340ccd333373ccd
noncomputable def c1270tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff343fcdcff34ffcd03f34cfcdccf34f3cdfcf37cfcd
noncomputable def c1270tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1270tlrl c1270tlrr
noncomputable def c1270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1270tll c1270tlr
noncomputable def c1270trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330e3cc38cff2f3fc8300ef33c8c3f2303cbc0f2333cbc3f2
noncomputable def c1270trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf33333cccff333cc0cc03330fc38ff0effc383333
noncomputable def c1270trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c1270trll c1270trlr
noncomputable def c1270trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccffc33f0ccff333fcc0fc033fcfcccff33ffcccc33f
noncomputable def c1270trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff30ffcf3ff33ffcfcfcff3f33cffcf3f0fcffff3f
noncomputable def c1270trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3903) c1270trrl c1270trrr
noncomputable def c1270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c1270trl c1270trr
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c1270t⟩
theorem c1270tlll_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlll.values = true := by
  decide +kernel
theorem c1270tllr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tllr.values = true := by
  decide +kernel
theorem c1270tll_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1270tlll c1270tllr (by decide +kernel) c1270tlll_closed c1270tllr_closed
theorem c1270tlrl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlrl.values = true := by
  decide +kernel
theorem c1270tlrr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlrr.values = true := by
  decide +kernel
theorem c1270tlr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1270tlrl c1270tlrr (by decide +kernel) c1270tlrl_closed c1270tlrr_closed
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1270tll c1270tlr (by decide +kernel) c1270tll_closed c1270tlr_closed
theorem c1270trll_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trll.values = true := by
  decide +kernel
theorem c1270trlr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trlr.values = true := by
  decide +kernel
theorem c1270trl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c1270trll c1270trlr (by decide +kernel) c1270trll_closed c1270trlr_closed
theorem c1270trrl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trrl.values = true := by
  decide +kernel
theorem c1270trrr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trrr.values = true := by
  decide +kernel
theorem c1270trr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3903) c1270trrl c1270trrr (by decide +kernel) c1270trrl_closed c1270trrr_closed
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c1270trl c1270trr (by decide +kernel) c1270trl_closed c1270trr_closed
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 23755917217
noncomputable def c1271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2cc3340032300cb00f1000c0f030003c430cd
noncomputable def c1271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc38000e0c0383cf2033cb0cf2333cb3cf2
noncomputable def c1271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1271tll c1271tlr
noncomputable def c1271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf338ccce0f3380cce30c3800cec033b0cce
noncomputable def c1271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccfc333fcccff033fcc0cc303f00cfcc33f
noncomputable def c1271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1271trl c1271trr
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1271t⟩
theorem c1271tll_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tll.values = true := by
  decide +kernel
theorem c1271tlr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tlr.values = true := by
  decide +kernel
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1271tll c1271tlr (by decide +kernel) c1271tll_closed c1271tlr_closed
theorem c1271trl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trl.values = true := by
  decide +kernel
theorem c1271trr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trr.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1271trl c1271trr (by decide +kernel) c1271trl_closed c1271trr_closed
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 715933537
noncomputable def c1272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcffc3c3c33f33f000c3c300fc0ff0
noncomputable def c1272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cff0ffcfff30f1
noncomputable def c1272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1272tll c1272tlr
noncomputable def c1272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038ffdf3f43fdcff7ffd
noncomputable def c1272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cf38fceff3bcce033b0ce33383ce
noncomputable def c1272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1272trl c1272trr
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1272t⟩
theorem c1272tll_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tll.values = true := by
  decide +kernel
theorem c1272tlr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tlr.values = true := by
  decide +kernel
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1272tll c1272tlr (by decide +kernel) c1272tll_closed c1272tlr_closed
theorem c1272trl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272trl.values = true := by
  decide +kernel
theorem c1272trr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272trr.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1272trl c1272trr (by decide +kernel) c1272trl_closed c1272trr_closed
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 715973237
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038c33c3c4cfdc0c83cccf3000c00c3c3003300f1
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 715973257
noncomputable def c1274tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccffc03cccf333f000c3c300fc0ff0
noncomputable def c1274tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc40fdc3f73f103c70f10fc4ff1
noncomputable def c1274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1274tll c1274tlr
noncomputable def c1274trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec0c800ec03bffd0ff73fd3ff4032
noncomputable def c1274trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383cec338ccef33b3ce
noncomputable def c1274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1274trl c1274trr
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1274t⟩
theorem c1274tll_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tll.values = true := by
  decide +kernel
theorem c1274tlr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tlr.values = true := by
  decide +kernel
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1274tll c1274tlr (by decide +kernel) c1274tll_closed c1274tlr_closed
theorem c1274trl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274trl.values = true := by
  decide +kernel
theorem c1274trr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274trr.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1274trl c1274trr (by decide +kernel) c1274trl_closed c1274trr_closed
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 715973277
noncomputable def c1275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce30cc00e00cb03230380f1c3c43cc00c3c30cf30cfd
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1275t⟩
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  decide +kernel
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 715973397
noncomputable def c1276tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdd8ca0550c807b6c80000000ca06f756dbbac02dd5b6eeb021756dbbac0017201edb200556dbbac0541401ee470004edbb6b80001b6edc50000000018051d200006000006dbb180015401ee4715056dbbac0
noncomputable def c1276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e0a0a80f6dde5baa03db77940028f6dde585eeddd6ea6f7bb775ba92aa03db779550bb775ba9baa0ddd6ea405bb775ba92aa0ddd6ea60a38003da50000ddb7694002b775ba982a0ddd6ea4b7bb775ba9
noncomputable def c1276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083980197) c1276tll c1276tlr
noncomputable def c1276trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1543db61baf7bedbb5565414000e1b8b7bedbb556016fb6ed55950bedbb55685efb6ed55a0a86dbb536baa001ed4d8aa86dbb5362aa001ed4d8002800050e82a00001438002edbb50e82a001ed4daea86dbb536
noncomputable def c1276trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ea80f72cab2aa03dcb2ae0a80f72cab0000ddb920caa38000483828e000120c0028f72cab85d4ddb61b9505376d86e2dd4ddb61baf750f6d86e2dd43db61ba1750f6d86e0154ddb61baf75376d86e
noncomputable def c1276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444467365998) c1276trl c1276trr
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444451189634) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x36dd807b6eda3db40018000), (unpackWindows 17 3 5 0x5ef785ee5bdd50b80b7baa10540aa85eea85d45ba950500aa828e551c0028000), c1276t⟩
theorem c1276tll_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tll.values = true := by
  decide +kernel
theorem c1276tlr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tlr.values = true := by
  decide +kernel
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083980197) c1276tll c1276tlr (by decide +kernel) c1276tll_closed c1276tlr_closed
theorem c1276trl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trl.values = true := by
  decide +kernel
theorem c1276trr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trr.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444467365998) c1276trl c1276trr (by decide +kernel) c1276trl_closed c1276trr_closed
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444451189634) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 715973437
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0323038cfd03c70f1f3f4ffc0ff33fc33f0030f0c3c3cf3f3ffc
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 715973457
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cccfdc0c8c0ecff00f100c3c300ff30f1
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 715973477
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce30cf00e00cb03230380f1c3c43fc00c3c30cff0cfd
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 715973537
noncomputable def c1280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc03fccff33f000c3c300fc0ff0
noncomputable def c1280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7ff133f73f103c70f10fc4ff1
noncomputable def c1280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1280tll c1280tlr
noncomputable def c1280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec038032cff4ffdfff7032
noncomputable def c1280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383cec338ccef33b3ce
noncomputable def c1280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1280trl c1280trr
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1280t⟩
theorem c1280tll_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tll.values = true := by
  decide +kernel
theorem c1280tlr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tlr.values = true := by
  decide +kernel
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1280tll c1280tlr (by decide +kernel) c1280tll_closed c1280tlr_closed
theorem c1280trl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280trl.values = true := by
  decide +kernel
theorem c1280trr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280trr.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1280trl c1280trr (by decide +kernel) c1280trl_closed c1280trr_closed
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 715973557
noncomputable def c1281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc03fccff33f000c3c300fc0ff0
noncomputable def c1281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7ff133f73f103c70f10fc4ff1
noncomputable def c1281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1281tll c1281tlr
noncomputable def c1281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec038032cff4ffdfff7032
noncomputable def c1281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383cec338ccef33b3ce
noncomputable def c1281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1281trl c1281trr
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1281t⟩
theorem c1281tll_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tll.values = true := by
  decide +kernel
theorem c1281tlr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tlr.values = true := by
  decide +kernel
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1281tll c1281tlr (by decide +kernel) c1281tll_closed c1281tlr_closed
theorem c1281trl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281trl.values = true := by
  decide +kernel
theorem c1281trr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281trr.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1281trl c1281trr (by decide +kernel) c1281trl_closed c1281trr_closed
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 715981217
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cfdf3f73fd3fc43f1cfc40f100c3c30c3c7ff1
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce30cf3cef3383ce3f380cec33b00ec0c800e3038cce
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 715989217
noncomputable def c1283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce30cc0ce0038c0e0f38cfd00c80f100c3c30c3c7032
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1283t⟩
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  decide +kernel
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 4555997217
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0ce0038c0e30cccfd00c80f100c3c30c3c7032
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 16075997217
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcc0e30cc3ffc3c4cfd00c3c3003c7032
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 17355997217
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffcccec038c0e30cccfd00c80f100c3c30c3c7032
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 18635997217
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bcfdc0cb0f100c3c3003c4cfd
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 22475997217
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x320c3f730fd3ffc43ff1cffc7fff133fc40ff1c3fc400f1000c0f030c03c7cff1
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3ff00ffc3033cc0cf03ff3cf3833ceccf38c0cec0038300ef033bf3ce
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 23755997217
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c0e0fcb3f23fc8cfd00c80f100c3c30c3c7032
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff3f38c33c3383cecf38cff
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 1035877257
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f103330cc00c00f0c3c00f1
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33333bcce00cf00e0034032c0c8c0e
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 1035893257
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e30cf032f3c400d30380f1c3c40cc00c3030c330cf1
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 1035973257
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40cc00c00f0c3c30cc
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333038ccef33b032ffc403d00cb00e
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 1035997257
noncomputable def c1293tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbab40cb6b00aad032dac082b40cb6b015a8000991c0000000060000055e918001540026470002832daa8
noncomputable def c1293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000e0b50565b5be955d596d6fa75090000ca50000f48ca0400065b57952aa4000329405565b5be9
noncomputable def c1293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1293tll c1293tlr
noncomputable def c1293trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aae0cb5558aad65b583e56a00cb555b5050019d36000a0001438002d5e950e0154dabf4995750019d36
noncomputable def c1293trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56a00065b2c00036af48301540065b2caa38000483baae0cb555a0ad0000866bab4000219b5038000483
noncomputable def c1293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245063267670) c1293trl c1293trr
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488206168962) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xce5b56d5e0cb6af48000), (unpackWindows 12 3 5 0xbab50568aad5d5782ae555d5a82aead41402a80028000), c1293t⟩
theorem c1293tll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tll.values = true := by
  decide +kernel
theorem c1293tlr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlr.values = true := by
  decide +kernel
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1293tll c1293tlr (by decide +kernel) c1293tll_closed c1293tlr_closed
theorem c1293trl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trl.values = true := by
  decide +kernel
theorem c1293trr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trr.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245063267670) c1293trl c1293trr (by decide +kernel) c1293trl_closed c1293trr_closed
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488206168962) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 6155845297
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f103330cc00c00f0c3c00f1
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33803330ccc0e00cb032c038cce
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 8715845297
noncomputable def c1295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33003cc0ef3c7032f0380f1c3c40cc00c3030c330cf1
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1295t⟩
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  decide +kernel
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 21515845297
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40cc00c00f0c3c30cc
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce30cf00effc4032c0c8c0e
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 1035853337
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd300c8cfcc33330c3cc003c4030c03c303330000c00c300fcc0c0cc
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfcf3ff3cfccf30f3cf3cf3033cf0cc300e30cc8cf320f03b3333
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 1035861337
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303303334c0320c03800f1000c0333030330030d
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 1035933337
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfd300c8cfcc33330c3cc003c4330c0fc303f30000c0333003030c0cc
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfcf3ff3cfccf30f3cf3cf3033cf0cc300e30cc8cf320f03b3333
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 1035941337
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400f13c3c7f0f1fccc0c0cc000c033303ccc3c0cc
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cfc0320c03bf00e3f3f7fcfdfccf40cfd0f3f4c032
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 2315845357
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc70cc00c30300330331
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303bc0e30cccf233c7cf1c0cbcf2
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 4875845357
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3038c3333cb0f1c0cbcf2fcc73313cc70cc00c00cc0cc40f1
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 11275845357
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc0e30cfcf2c0c8cf230380f13cc7f310cc403003330ccccc70f1
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 12555845357
noncomputable def c1304tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x529a51c8527c14a69c52149f0529a01c8527c14a69072149f0000051064e140000000000c000000410243000000144090c00014a0002521c
noncomputable def c1304tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1400002838014a721497690052800001c08000500949729000000003140400004090c50100001064e1404014a52149769
noncomputable def c1304tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90823287394940) c1304tlll c1304tllr
noncomputable def c1304tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x529a71c51f4214a6807147d08529a41c51f4214a6947147d08000551064d3a0001544092838014a51041a2600529c5106898529a71441f42
noncomputable def c1304tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1c510240c528700000903000014410240c529751c84d4a14a5dc5213528529701c84d4a14a5d07213528529771c84d4a
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1473173933386) c1304tlrl c1304tlrr
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22565505550) c1304tll c1304tlr
noncomputable def c1304trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x529751c7143714a5dc51c50dc529701c7143714a5d071c50dc015700071437000010714405c55cd00001c2700015c51064ac000551071437
noncomputable def c1304trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x29a7c071c854ca69f5107215329a7dc51c854ca69f71c5214329a7c0714850ca69f41c5214329a7d4714850ca69f00072153
noncomputable def c1304trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90810402411575) c1304trll c1304trlr
noncomputable def c1304trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x297350714721c014d71441c67297340714721c014a51c5105f29a7d471c854ca69f71c72153000140714417c014a71c5105f
noncomputable def c1304trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x29735c71c721ca5cd41c71c8729735471c721ca5cd71471c8729735c714721ca5cd00071c8729735441c721ca5cd01c71c87
noncomputable def c1304trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182301258751111) c1304trrl c1304trrr
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183202933580115) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1900285975) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 6 0x1c72151c85072101c85c52171c71471c41c70071c71471441c00071441971c51471441c500714714414410510250409000240000), (unpackWindows 6 3 6 0x14a6852970055c014a000140000), c1304t⟩
theorem c1304tlll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlll.values = true := by
  decide +kernel
theorem c1304tllr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tllr.values = true := by
  decide +kernel
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90823287394940) c1304tlll c1304tllr (by decide +kernel) c1304tlll_closed c1304tllr_closed
theorem c1304tlrl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlrl.values = true := by
  decide +kernel
theorem c1304tlrr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlrr.values = true := by
  decide +kernel
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1473173933386) c1304tlrl c1304tlrr (by decide +kernel) c1304tlrl_closed c1304tlrr_closed
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22565505550) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trll.values = true := by
  decide +kernel
theorem c1304trlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trlr.values = true := by
  decide +kernel
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90810402411575) c1304trll c1304trlr (by decide +kernel) c1304trll_closed c1304trlr_closed
theorem c1304trrl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trrl.values = true := by
  decide +kernel
theorem c1304trrr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trrr.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182301258751111) c1304trrl c1304trrr (by decide +kernel) c1304trrl_closed c1304trrr_closed
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183202933580115) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1900285975) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 24075845357
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c00ccc333331
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bcce30cf00ec0c8cf2f3c8c0e
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
