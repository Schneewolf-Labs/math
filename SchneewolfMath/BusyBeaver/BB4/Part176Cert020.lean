import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1653M : Machine 4 := unpackMachine4 16681037357
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4033103cc403cc000c0f0cc033300fcc
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc3ff20c0f83cf2fc0c833320c3c833f2
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 20521037357
noncomputable def c1654tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c4f3cc03f30ffcc3c330fccc000c000f00033003cc
noncomputable def c1654tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc34f00d3f034330d3fcc400f100cc4f33103cc403f1
noncomputable def c1654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c1654tll c1654tlr
noncomputable def c1654trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcbf0f20f3cbfcf2fcccbff323fc37f032ff0c830f2
noncomputable def c1654trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f0f3f8303f030fc3c3e0ffcbfff20c0f830fe
noncomputable def c1654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1654trl c1654trr
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1654t⟩
theorem c1654tll_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tll.values = true := by
  decide +kernel
theorem c1654tlr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tlr.values = true := by
  decide +kernel
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c1654tll c1654tlr (by decide +kernel) c1654tll_closed c1654tlr_closed
theorem c1654trl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trl.values = true := by
  decide +kernel
theorem c1654trr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trr.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1654trl c1654trr (by decide +kernel) c1654trl_closed c1654trr_closed
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 21801037357
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10cc34fc313ccc4ff313cf30ffcc000c0f0cc3f330f031
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e030fff3f2fffc8303effccbf0f2fc0cbfc32fcccbfcf2
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 23081037357
noncomputable def c1656tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c4ffcc3c0c4fccc000c003f03c330f3cc
noncomputable def c1656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf34f0cd3f334330d3fcc400f103fc43f0d
noncomputable def c1656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1656tll c1656tlr
noncomputable def c1656trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcbf0f2ff3cbff32fc0cbfc32fccc800f2
noncomputable def c1656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc0c3f0ccfc33fe0c0f83c3e033f83ffe
noncomputable def c1656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c1656trl c1656trr
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1656t⟩
theorem c1656tll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tll.values = true := by
  decide +kernel
theorem c1656tlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlr.values = true := by
  decide +kernel
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1656tll c1656tlr (by decide +kernel) c1656tll_closed c1656tlr_closed
theorem c1656trl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trl.values = true := by
  decide +kernel
theorem c1656trr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trr.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c1656trl c1656trr (by decide +kernel) c1656trl_closed c1656trr_closed
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 105077357
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3f0c8f3dfcf4c3e03c4c31f0c4ccc00c300cf33033d
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 233077357
noncomputable def c1658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30cc3e330fc323cf7f3dc0f833d03c70f130c40303333cccf0c733d
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1658t⟩
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  decide +kernel
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 553077357
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d33c7cf10cf7c3100c0cccf3300f1
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff3e330c33ef0c8c3ef0f8f3e
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 809077357
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330fbf3df0cbc330cf40f1f0f7ccc00c0cccf0c4f3d
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 873077357
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc3efcf7c32f0f80f10cf7ccc00c0cccf0c4f3d
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 1321117357
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4f031030c403310333003cc000c0030c3c3300fcc
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0cfc83ff20c0f830f20ccf7f0320ccc83cf2
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 3881117357
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf7f032cccf730f10ccf4f33dc03c7f031003c7f0cc000c0f0cc3c0c430f1
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33fc33e0333f033e3c0f8033e30cfb0ccf
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 7721117357
noncomputable def c1664tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x188f1c5000071ad71400011e35c52abb8007714000000006000003b721800152001dc5000035ad714
noncomputable def c1664tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa03bb69400071ae28100011e38a040006e4328101520000a06abb80002810000000ca0400035ae281
noncomputable def c1664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730072558676) c1664tll c1664tlr
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4fea776e4bc0001ddb917000b2c4789c002e23c6ba000bc6b5ae8002c78d6ba2a7e03babbbf558000b9e000a0001238002bb7248e2a4a0000e080549ddbfc9fd5603bb774054ee588fd5dca0000e08002b5ad6ba
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1372913169849) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x188f0eedee5876e52c44077478de35ad6b40038000), (unpackWindows 7 3 5 0x54feabba7f5fd5602a40028000), c1664t⟩
theorem c1664tll_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tll.values = true := by
  decide +kernel
theorem c1664tlr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tlr.values = true := by
  decide +kernel
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730072558676) c1664tll c1664tlr (by decide +kernel) c1664tll_closed c1664tlr_closed
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1372913169849) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 9001117357
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c3ff20c0f83cf2fc0c830f20cfc800f100cc40f3103f3000303c33003cc3c0c4333d
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 10281117357
noncomputable def c1666tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c7f031003c7f0cc000c00cf03c330f031
noncomputable def c1666tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf4f03d0ccf7fcf1fc3c43cf13f3c403f1
noncomputable def c1666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1666tll c1666tlr
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff33c3ccf3f33c30cf0c3f83cfe0333cf33e00cf8333e3c0fbf03200cc8303efc0fbf33e
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1666t⟩
theorem c1666tll_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tll.values = true := by
  decide +kernel
theorem c1666tlr_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tlr.values = true := by
  decide +kernel
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1666tll c1666tlr (by decide +kernel) c1666tll_closed c1666tlr_closed
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 15401117357
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fff0320c0f800f1000c0f0cc3c0c4333d
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 16681117357
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf4f0f1fc3c4333d3c0c7f031000c0f0ccfc33000f1
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cff0f3fcfcff0ccf8f33efc0c8303efc0fbf33e
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 20521117357
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd3f3f400f103fc4333d03f30f031000c003f03c3300f31
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc3ffe033fc33ff0ffc8303e3fff7f0320cfc833fe
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 23081117357
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff43ffd3c3f4fcfd0cff400f103fc4f0cc000c00ff03c0c4333d
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc3ffe033fc33ff0c0f833fefc0c803f203fc80ffe
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 40965377
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3efcfbc3ef0c8c3e0cf80f133c7ccc00c0cccf0c7cf1
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 1320973397
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7c3103c4cf1c3c0ccc00c303003c3ccc
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fcfe0c3cf0f30fbc3effc7c0df0c8cfe
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 1320989397
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0d3fc7ff10fc40f1c3c73f1f333cf033330f000c00f033c3c31
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff3fb0fe33f830f30fb032f0c8fcd0f373cdff340fe
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 1321013397
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f1f333c3133c4c0cf0300f000c3030c3c0ccc
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3fc3e33fbc32ffc7c0d30fbcfe
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 1321029397
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f0c40f10fc4ccc00c00f0c3c3ccc
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff3f830f3c3fc3ef037c3230f8cfe
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 1321037397
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c4cccf3300f000c3030c3c3c31
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30ff0f8cfef037c3230fbcfe
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 1321053397
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7c3103c7cf133330f0f033c3000c303003c3ccc
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0ff3f8c0f0c3cc3ef0fbcfdf0f4cfdf0c8cfe
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 1321061397
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f0c40f10fc4ccc00c00f0c3c3ccc
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ccfef0f7c3230fbcfe
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 1321069397
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f0c40f10fc4ccc00c00f0c3c3ccc
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ccfef0f7c3230fbcfe
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 1321093397
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f0c40f10fc4ccc00c00f0c3c3ccc
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ccfef0f7c3230fbcfe
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 1321101397
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1f0f43f1f0c40f13fc73f033330f000c00f00fc3ccc
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fffef3f8ffe0c3fc3230f8ffdf3f43fdfff4cfe
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 1321109397
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f0c40f10fc4ccc00c00f0c3c3ccc
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ccfef0f7c3230fbcfe
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 2600965397
noncomputable def c1683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f30f830fcc3c0f1c3c7ccc00c0cccf0c7c32
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1683t⟩
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  decide +kernel
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 3880989397
noncomputable def c1684tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c7ff03333ccc0fc33f000c0cf0f3c0ff0
noncomputable def c1684tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37c0d3337ccd3fc7ff1c3c43f1cfc4c0d
noncomputable def c1684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1684tll c1684tlr
noncomputable def c1684trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03f83f2cfcb03ef0c80f23f37fcdc0cb0f2
noncomputable def c1684trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fcff8ffe33fbcfe0ffbffe
noncomputable def c1684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1684trl c1684trr
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1684t⟩
theorem c1684tll_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tll.values = true := by
  decide +kernel
theorem c1684tlr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tlr.values = true := by
  decide +kernel
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1684tll c1684tlr (by decide +kernel) c1684tll_closed c1684tlr_closed
theorem c1684trl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684trl.values = true := by
  decide +kernel
theorem c1684trr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684trr.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1684trl c1684trr (by decide +kernel) c1684trl_closed c1684trr_closed
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 3881029397
noncomputable def c1685tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c31fcc7ccc3f33fcc3fc3ff000c00f00fc0ccc
noncomputable def c1685tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0df3343cd3fc7ff133c7cf10fc7c0d
noncomputable def c1685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1685tll c1685tlr
noncomputable def c1685trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83f2cfcbff203cb0f2f0c8332fccbcf2
noncomputable def c1685trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fffe0c3cf0f33fbcfe0cf8f3efcf8ffe
noncomputable def c1685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1685trl c1685trr
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1685t⟩
theorem c1685tll_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tll.values = true := by
  decide +kernel
theorem c1685tlr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tlr.values = true := by
  decide +kernel
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1685tll c1685tlr (by decide +kernel) c1685tll_closed c1685tlr_closed
theorem c1685trl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685trl.values = true := by
  decide +kernel
theorem c1685trr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685trr.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1685trl c1685trr (by decide +kernel) c1685trl_closed c1685trr_closed
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 3881053397
noncomputable def c1686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf030ff0ffc3cf000c3c3033c03f0
noncomputable def c1686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f1f0f7c31f330fccff300f1
noncomputable def c1686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1686tll c1686tlr
noncomputable def c1686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f2c3cb0320ff4ffdfff7c32
noncomputable def c1686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f30f8cfe3ffbc0f
noncomputable def c1686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1686trl c1686trr
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1686t⟩
theorem c1686tll_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tll.values = true := by
  decide +kernel
theorem c1686tlr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tlr.values = true := by
  decide +kernel
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1686tll c1686tlr (by decide +kernel) c1686tll_closed c1686tlr_closed
theorem c1686trl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686trl.values = true := by
  decide +kernel
theorem c1686trr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686trr.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1686trl c1686trr (by decide +kernel) c1686trl_closed c1686trr_closed
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 3881061397
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3d03c43f133f4cccf330ff000c03f0ffc3c31
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f33f8ffe0c3c3f2cfc80f2fff7c32c3c8c3e
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 3881069397
noncomputable def c1688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f43f1f0f43fdf0c4cccf330ff000c03f0ffc00f1
noncomputable def c1688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fffef3f8ffe0c3cc3ef0f83f203cb0f2cfc8cfe
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1688t⟩
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tl.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tr.values = true := by
  decide +kernel
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 3881093397
noncomputable def c1689tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd3cff4f031003c40ff13c33033cc000c033f003fc03fcc
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c33fe0fff8330f00fc80ff23fff7f032303c8303e
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1689t⟩
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tl.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 3881101397
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3d03c43f133f4cccf330ff000c03f0ffc3c31
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f33f8ffe0c3c3f2cfc80f2fff7c32c3c8c3e
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 3881109397
noncomputable def c1691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffd33f43f1f0f7cfdf0c4cccf330ff000c03f0ffc00f1
noncomputable def c1691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ffff83fe3ff830f33fb3f230fb0f2f0c80f20fcbcfe
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1691t⟩
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tl.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tr.values = true := by
  decide +kernel
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 5224965397
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f1c3c7ccc00c000c3333c31
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3f0c3000f003030c30f
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 5352965397
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3f0c330f80c30c3fc3203c70f130c40303333cccf0c403e
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 5608965397
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33320fcc800f10ccc40f31fc0c80fcc3c0c40ccc000c0f0cc0cf300c31
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c0f0f3330c03c303f0c030303c0c3ff23f3c833f20c0f8c0c3
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 5992965397
noncomputable def c1695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3c0f3c3cf30ff0c80f1c3c7ccc00c0cccf0c4c3e
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1695t⟩
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  decide +kernel
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 7784965397
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc400f13c0c4fc313ccc4fccc3cf300c0c000c00c303c330ffcc
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f0c0f83c3e0000ffcf2fcfcbff32ff0cbf332fc3cbfff2
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 7848965397
noncomputable def c1697tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3632749cd28d89dd273400287749cd22d8c9d2734a362001dc500001dd27140000000060005580077148b62001dc522d89dd2734
noncomputable def c1697tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22d8c9d7734a362775dcd000a1dd77340011275dcd00041dd77348b637749cd28d8ddd273400297749cd22d89dd7734
noncomputable def c1697tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2761762612) c1697tlll c1697tllr
noncomputable def c1697tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa362001dae62d880002810000000ca062d880076b9a363775dcd000a5dd77340029275dcd00045dd77348b63775dcd00558000281
noncomputable def c1697tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22d8ddd26b9a3632749ae400a49d26b900117749ae400449d26b98b627749ae68d89dd26b900287749ae62d8c9d26b9
noncomputable def c1697tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1105012409) c1697tlrl c1697tlrr
noncomputable def c1697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2806972774196) c1697tll c1697tlr
noncomputable def c1697trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x29775dae400a49d76b98b63775dae68d8ddd76b90028775dae62d8c9d76b900297749ae62d89dd76b9a362775dae68d8c9d76b9
noncomputable def c1697trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x146ba4ebca051a03baf28086ba4ebca6c5ae93af2808680eebca6c4a0000e08002800058e6c5a0002279b1680eebca
noncomputable def c1697trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497154) c1697trll c1697trlr
noncomputable def c1697trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3a4e403051ae93a379b16baee8de051aebba37814680ee8de6c5aebbaf28146baeebca6c5a03ba379b16ba4e8de
noncomputable def c1697trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3aeea536c5aebba51c146baee9470000e93a94db16ba4e947000a03ba4bdb1680ee947051a03ba51c146ba4e947
noncomputable def c1697trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61794851) c1697trrl c1697trrr
noncomputable def c1697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36166364106) c1697trl c1697trr
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2806993725113) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1775e4eb9dd7bba52748ee93aee749c03b80038000), (unpackWindows 9 3 5 0x14a36316c4146b62d015600200028000), c1697t⟩
theorem c1697tlll_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tlll.values = true := by
  decide +kernel
theorem c1697tllr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tllr.values = true := by
  decide +kernel
theorem c1697tll_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2761762612) c1697tlll c1697tllr (by decide +kernel) c1697tlll_closed c1697tllr_closed
theorem c1697tlrl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tlrl.values = true := by
  decide +kernel
theorem c1697tlrr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tlrr.values = true := by
  decide +kernel
theorem c1697tlr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1105012409) c1697tlrl c1697tlrr (by decide +kernel) c1697tlrl_closed c1697tlrr_closed
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2806972774196) c1697tll c1697tlr (by decide +kernel) c1697tll_closed c1697tlr_closed
theorem c1697trll_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trll.values = true := by
  decide +kernel
theorem c1697trlr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trlr.values = true := by
  decide +kernel
theorem c1697trl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497154) c1697trll c1697trlr (by decide +kernel) c1697trll_closed c1697trlr_closed
theorem c1697trrl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trrl.values = true := by
  decide +kernel
theorem c1697trrr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trrr.values = true := by
  decide +kernel
theorem c1697trr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61794851) c1697trrl c1697trrr (by decide +kernel) c1697trrl_closed c1697trrr_closed
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36166364106) c1697trl c1697trr (by decide +kernel) c1697trl_closed c1697trr_closed
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2806993725113) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 7976965397
noncomputable def c1698tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1975800776c02187749d711861dd275cc6187749d710ce0010ab000000000600055800771400007749c530ce0010ab0
noncomputable def c1698tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10cb80105d62aca0000e0aebd8000382000a00016391860215bf10000000ca059758000dc102180856fc71860215bf1
noncomputable def c1698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232129) c1698tll c1698tlr
noncomputable def c1698trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x318c3a4ec330010e93b0cc08c3a4ec334630e93b0cd0cb80ee92f0000e93900d9c6000081f000a03ba4bf0cb80ee92f
noncomputable def c1698trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc61803bb92c08600eee4b461803bb92d18c1dd263bc338001d8ec0041dd263b023077498ef18c1dd263b
noncomputable def c1698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1154809361979) c1698trl c1698trr
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3353161565654) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1dd2002003b80038000), (unpackWindows 15 3 5 0x186710ce6318463004630cba197c6188c3008632eb015600200028000), c1698t⟩
theorem c1698tll_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tll.values = true := by
  decide +kernel
theorem c1698tlr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tlr.values = true := by
  decide +kernel
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232129) c1698tll c1698tlr (by decide +kernel) c1698tll_closed c1698tlr_closed
theorem c1698trl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trl.values = true := by
  decide +kernel
theorem c1698trr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trr.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1154809361979) c1698trl c1698trr (by decide +kernel) c1698trl_closed c1698trr_closed
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3353161565654) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 8104965397
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c7f0323f0c4f3313fcc4f3cc3ff30f0cc000c00c0c3f330f031
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c303e0f0f80003ff3cbf3f2fcccbff32fc3cbfff2
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 8168965397
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c8ff31003c4fc313c0c40c313ccc4ffcc3f330f3cc3c33000300303000cc033300031
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c03030cc3c3c3efffc8303e0000ffcf2ffccbf0f2fccc83c32ff0c833320fccbf3f2
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 8296965397
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c7f0323f0c4f3313fcc4f3cc3ff30f0cc000c00c0c3f330f031
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c303e0f0f80003ff3cbf3f2fcccbff32fc3cbfff2
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 8488965397
noncomputable def c1702tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf303ccc3f33030cc000c00c3003030f0cc
noncomputable def c1702tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c8ff31003c4fc310c0c4f0310f0c4f331
noncomputable def c1702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c1702tll c1702tlr
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c030f0cc3c3c3efffc8303e000cffcf2ffccbf0f2fccc8fc32ff0c8f3323fccbf3f2
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1702t⟩
theorem c1702tll_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tll.values = true := by
  decide +kernel
theorem c1702tlr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tlr.values = true := by
  decide +kernel
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c1702tll c1702tlr (by decide +kernel) c1702tll_closed c1702tlr_closed
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 8552965397
noncomputable def c1703tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3003cc3cf30f0cc000c00c0c00330fccc
noncomputable def c1703tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c83032fc0c8ff313c0c4fc313ccc400f1
noncomputable def c1703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c1703tll c1703tlr
noncomputable def c1703trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcbfcf20cfcbf0f2fcccbff320c3c83cf2
noncomputable def c1703trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0f330cc3c0033fffc8303e0f0f80333
noncomputable def c1703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1703trl c1703trr
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1703t⟩
theorem c1703tll_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tll.values = true := by
  decide +kernel
theorem c1703tlr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tlr.values = true := by
  decide +kernel
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c1703tll c1703tlr (by decide +kernel) c1703tll_closed c1703tlr_closed
theorem c1703trl_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703trl.values = true := by
  decide +kernel
theorem c1703trr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703trr.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1703trl c1703trr (by decide +kernel) c1703trl_closed c1703trr_closed
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 8616965397
noncomputable def c1704tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0300c0c0f030f00c000c0000c0c033f00c
noncomputable def c1704tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff333f0cc3f333ff0c3cc33f30c3fc30f0cc
noncomputable def c1704tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261132) c1704tlll c1704tllr
noncomputable def c1704tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcbfcf2fcfcbff32ff0cbf332fc3c800f13ccc4ff313c0c7f3cc3ff33ffcc3f0c7f032
noncomputable def c1704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1704tll c1704tlr
noncomputable def c1704trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcffcf3fcfcfff33fccccff33fc3cffc330f0ccfc333c0cc3c3e000cc3033fc0ccf333
noncomputable def c1704trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3ffccffcf3fff0f0fc3cff0ffc33cf30fff03c330f0f03c300f3c03ff00f3f03ff30f
noncomputable def c1704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1704trl c1704trr
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1704t⟩
theorem c1704tlll_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tlll.values = true := by
  decide +kernel
theorem c1704tllr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tllr.values = true := by
  decide +kernel
theorem c1704tll_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261132) c1704tlll c1704tllr (by decide +kernel) c1704tlll_closed c1704tllr_closed
theorem c1704tlr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tlr.values = true := by
  decide +kernel
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1704tll c1704tlr (by decide +kernel) c1704tll_closed c1704tlr_closed
theorem c1704trl_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704trl.values = true := by
  decide +kernel
theorem c1704trr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704trr.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1704trl c1704trr (by decide +kernel) c1704trl_closed c1704trr_closed
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 8808965397
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c7f0323f0c4f3313fcc4f3cc3ff30f0cc000c00c0c3f330f031
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c303e0f0f80033ff3cbf3f2fcccbff32fc3cbfff2
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 8936965397
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f032ff0c8ff313f0c4f331003c4f3cc3ff30f0cc000c00c0c3f330f031
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c03f3000cc00f303fcffff20c0fbfcf2ffccbf0f2fcfc83c3e
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 9000973397
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c4fcf1fc3c400f13c3c40cf13c0c4f0ccfc330c330000c00330f0cc3f031
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3ff33e0ccf8f33e0cc3ff0320c0f8fc0d030343c0dff037f03e
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 9001013397
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103034fc313ccc4ff313cf30ffcc000c0f0cc3f330f031
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3ffff20c0f83c3efc3cbfcf2ff0cbf332ffccbf3f2
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 9001029397
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc340c0d3f03403f13fcc400f13c034fc313ff30f0313f3300030003c0f0cc3cf30f331
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f0f3f8330f0f0fbfff20c0f830feff3cbff32fc3cbfc32000cbf032fcccbf3f2
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 9001101397
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1030f4fc313ccc4ff313cf30ffcc000c0f0cc3f330f031
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3ffff20c0f83c3efc3cbfcf2ff0cbf332ffccbf3f2
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 9001109397
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cff4f0fd3f3f40ff13fcc400f1030f4fc313ff30f0313f330003000fc0f0cc3cf30f331
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f0fff8330f0f0fbfff20c0f833feff3c800f2fc3cbf332fc0cbfc32ffccbf3f2
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 10280989397
noncomputable def c1712tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x780eb66c01520000a06d649d6b8c82d9275ae3225649d6b8c80152b67632256480078c8b592001e32005480076140000000060000033071802d92001e32132a80078c8
noncomputable def c1712tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x132b2d71b252dacb5c6c96d6b00f1b252dac03c6c9656b00f1b25016cb5c6c94054ad9891d016c03c6c96d64800091d0001838ca06564800091d4caa000247532b00f1b25
noncomputable def c1712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1712tll c1712tlr
noncomputable def c1712trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b30748e00007661e580002d98382b2640000e0a5590000382000a000123800780ecde12d9275b25d6d6480eb92db5acb5c6c94002b3b1b25b26403c6d54a928000382
noncomputable def c1712trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x280ecc27000075b30fc05b2d9d4c695ac75ad31ad6b1d6b4c62a6475b3b8a56b00074c6b5ac001d31932b00074c603f6001d6cac9900eb5b22dac001d318b6b1d6b4c6
noncomputable def c1712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3064727632558) c1712trl c1712trr
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2571390884645) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2d9d5b3075b00761d6b01d6cc1c0038000), (unpackWindows 14 3 5 0x2d6b4ad62dac995805b2655b264003ed64cac92d9202a40028000), c1712t⟩
theorem c1712tll_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tll.values = true := by
  decide +kernel
theorem c1712tlr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tlr.values = true := by
  decide +kernel
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1712tll c1712tlr (by decide +kernel) c1712tll_closed c1712tlr_closed
theorem c1712trl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712trl.values = true := by
  decide +kernel
theorem c1712trr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712trr.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3064727632558) c1712trl c1712trr (by decide +kernel) c1712trl_closed c1712trr_closed
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2571390884645) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 10281013397
noncomputable def c1713tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30cccf330fccf030f0c00c00f03033f0c
noncomputable def c1713tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337ff1f037f0d03c7cf1f0c4f31fcc43f1
noncomputable def c1713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1713tll c1713tlr
noncomputable def c1713trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3ef0f8f3ef3cbff200cbc32fcc803e
noncomputable def c1713trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00ff3f8ffefff8c0f
noncomputable def c1713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1713trl c1713trr
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1713t⟩
theorem c1713tll_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tll.values = true := by
  decide +kernel
theorem c1713tlr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tlr.values = true := by
  decide +kernel
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1713tll c1713tlr (by decide +kernel) c1713tll_closed c1713tlr_closed
theorem c1713trl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713trl.values = true := by
  decide +kernel
theorem c1713trr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713trr.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1713trl c1713trr (by decide +kernel) c1713trl_closed c1713trr_closed
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 10281029397
noncomputable def c1714tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7fcc30c7ccc00c00f03330fcc
noncomputable def c1714tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0dfc343f1fcc40f1f3c7ff1
noncomputable def c1714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1714tll c1714tlr
noncomputable def c1714trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30fbcf200cbc32fccbff2
noncomputable def c1714trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffefcf8cfef3fbffe
noncomputable def c1714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1714trl c1714trr
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1714t⟩
theorem c1714tll_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tll.values = true := by
  decide +kernel
theorem c1714tlr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tlr.values = true := by
  decide +kernel
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1714tll c1714tlr (by decide +kernel) c1714tll_closed c1714tlr_closed
theorem c1714trl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714trl.values = true := by
  decide +kernel
theorem c1714trr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714trr.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1714trl c1714trr (by decide +kernel) c1714trl_closed c1714trr_closed
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 10281037397
noncomputable def c1715tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31ff30c31f0c7ccc00c00f03330fcc
noncomputable def c1715tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37f0df337ff103c7cf10fc7c0d
noncomputable def c1715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1715tll c1715tlr
noncomputable def c1715trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbff2f0cbf32f3c803e
noncomputable def c1715trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0ff3f8ffefffbc0f
noncomputable def c1715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1715trl c1715trr
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1715t⟩
theorem c1715tll_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tll.values = true := by
  decide +kernel
theorem c1715tlr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tlr.values = true := by
  decide +kernel
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1715tll c1715tlr (by decide +kernel) c1715tll_closed c1715tlr_closed
theorem c1715trl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715trl.values = true := by
  decide +kernel
theorem c1715trr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715trr.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1715trl c1715trr (by decide +kernel) c1715trl_closed c1715trr_closed
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 10281053397
noncomputable def c1716tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc3f33c0cfc30ccc03c3cf000c3c30fcc3ff0
noncomputable def c1716tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf43f1ffc7c3dfcc40f130c7c313cc7cf1
noncomputable def c1716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1716tll c1716tlr
noncomputable def c1716trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbcf2ffc803e00cbc32f3f4ffdfff7f32
noncomputable def c1716trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f3ffbffefcf8cfef3f8c0f
noncomputable def c1716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1716trl c1716trr
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1716t⟩
theorem c1716tll_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tll.values = true := by
  decide +kernel
theorem c1716tlr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tlr.values = true := by
  decide +kernel
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1716tll c1716tlr (by decide +kernel) c1716tll_closed c1716tlr_closed
theorem c1716trl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716trl.values = true := by
  decide +kernel
theorem c1716trr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716trr.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1716trl c1716trr (by decide +kernel) c1716trl_closed c1716trr_closed
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 10281061397
noncomputable def c1717tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7fcc30c7ccc00c00f03330fcc
noncomputable def c1717tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf43f1fcc40f1f3c7ff1
noncomputable def c1717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1717tll c1717tlr
noncomputable def c1717trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30fbcf200cbc32fccbff2
noncomputable def c1717trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffefcf8cfef3fbffe
noncomputable def c1717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1717trl c1717trr
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1717t⟩
theorem c1717tll_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tll.values = true := by
  decide +kernel
theorem c1717tlr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tlr.values = true := by
  decide +kernel
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1717tll c1717tlr (by decide +kernel) c1717tll_closed c1717tlr_closed
theorem c1717trl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717trl.values = true := by
  decide +kernel
theorem c1717trr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717trr.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1717trl c1717trr (by decide +kernel) c1717trl_closed c1717trr_closed
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 10281069397
noncomputable def c1718tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7fcc30c7ccc00c00f03330fcc
noncomputable def c1718tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf43f1fcc40f1f3c7ff1
noncomputable def c1718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1718tll c1718tlr
noncomputable def c1718trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30fbcf200cbc32fccbff2
noncomputable def c1718trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffefcf8cfef3fbffe
noncomputable def c1718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1718trl c1718trr
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1718t⟩
theorem c1718tll_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tll.values = true := by
  decide +kernel
theorem c1718tlr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tlr.values = true := by
  decide +kernel
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1718tll c1718tlr (by decide +kernel) c1718tll_closed c1718tlr_closed
theorem c1718trl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718trl.values = true := by
  decide +kernel
theorem c1718trr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718trr.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1718trl c1718trr (by decide +kernel) c1718trl_closed c1718trr_closed
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 10281093397
noncomputable def c1719tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7fcc30c7ccc00c00f03330fcc
noncomputable def c1719tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf43f1fcc40f1f3c7ff1
noncomputable def c1719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1719tll c1719tlr
noncomputable def c1719trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30fbcf200cbc32fccbff2
noncomputable def c1719trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffefcf8cfef3fbffe
noncomputable def c1719tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1719trl c1719trr
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1719t⟩
theorem c1719tll_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tll.values = true := by
  decide +kernel
theorem c1719tlr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tlr.values = true := by
  decide +kernel
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1719tll c1719tlr (by decide +kernel) c1719tll_closed c1719tlr_closed
theorem c1719trl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719trl.values = true := by
  decide +kernel
theorem c1719trr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719trr.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1719trl c1719trr (by decide +kernel) c1719trl_closed c1719trr_closed
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 10281101397
noncomputable def c1720tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31ff30c31f0c7ccc00c00f03330fcc
noncomputable def c1720tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdfcf4cfdf3f7ff103c7cf10fc7c3d
noncomputable def c1720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1720tll c1720tlr
noncomputable def c1720trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3effc803e30fbf32fff4032f0cbcf2
noncomputable def c1720trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffefcf8cfef3fbffe
noncomputable def c1720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1720trl c1720trr
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1720t⟩
theorem c1720tll_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tll.values = true := by
  decide +kernel
theorem c1720tlr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tlr.values = true := by
  decide +kernel
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1720tll c1720tlr (by decide +kernel) c1720tll_closed c1720tlr_closed
theorem c1720trl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720trl.values = true := by
  decide +kernel
theorem c1720trr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720trr.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1720trl c1720trr (by decide +kernel) c1720trl_closed c1720trr_closed
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 10281109397
noncomputable def c1721tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7fcc30c7ccc00c00f03330fcc
noncomputable def c1721tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf43f1fcc40f1f3c7ff1
noncomputable def c1721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1721tll c1721tlr
noncomputable def c1721trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30fbcf200cbc32fccbff2
noncomputable def c1721trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffefcf8cfef3fbffe
noncomputable def c1721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1721trl c1721trr
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1721t⟩
theorem c1721tll_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tll.values = true := by
  decide +kernel
theorem c1721tlr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tlr.values = true := by
  decide +kernel
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1721tll c1721tlr (by decide +kernel) c1721tll_closed c1721tlr_closed
theorem c1721trl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721trl.values = true := by
  decide +kernel
theorem c1721trr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721trr.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1721trl c1721trr (by decide +kernel) c1721trl_closed c1721trr_closed
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 10281117397
noncomputable def c1722tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4c31f0c4f31f330fcc00c00f03333fcc
noncomputable def c1722tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbf3df3f7ffd3fc7ff133c7cf10fc7c3d
noncomputable def c1722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1722tll c1722tlr
noncomputable def c1722trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833e3cfbf3e00f8c3efccbcf2ffcbc3e
noncomputable def c1722trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f3ffbffe0c3ff0f
noncomputable def c1722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1722trl c1722trr
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1722t⟩
theorem c1722tll_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tll.values = true := by
  decide +kernel
theorem c1722tlr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tlr.values = true := by
  decide +kernel
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1722tll c1722tlr (by decide +kernel) c1722tll_closed c1722tlr_closed
theorem c1722trl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722trl.values = true := by
  decide +kernel
theorem c1722trr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722trr.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1722trl c1722trr (by decide +kernel) c1722trl_closed c1722trr_closed
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 11624965397
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c7f0323f0c4f3313fcc4f3cc3ff30f0cc000c00c303f330f031
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f0f0f800030303ff3f2fffcbf0f2fcccbff32ff3c8303e
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
