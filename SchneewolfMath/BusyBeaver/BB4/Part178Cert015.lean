import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c1498M : Machine 4 := unpackMachine4 14701021217
noncomputable def c1498tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xb00001b7f00000000003281016b900f9bdc8016b9e6f7bdc8016b91f37bdc8016b90007cdc8000b01f37c7b0000b0def7c7b0000b0e6f7c7b0000b900000d9800000000001802d52b00000180000b000f967b0016b9def7bdc8
noncomputable def c1498tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x500f9665500005def7c65500005def8fac1000051f2cfac1000050036fac100005e6f8fac1000b50007cb2500000e6f8c615000000037c615000001f2cc61500000df18c2810000006f8c28100000def8c615016a900003e2d
noncomputable def c1498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3851993729) c1498tll c1498tlr
noncomputable def c1498trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xb50001b4be000b5def7c4be000050037c83200005def8c83200005e6f8c832000b500f964be000050000048e000b51f37be65000b500f9be65000b5def7be65000051f37c655000050001be65000b5e6f7be65000051f2cc832
noncomputable def c1498trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x16a91f37b973016a900f9b973016a9def7b973016a90007c95b016a9000005ef016a9e6f7b973000b5e6f72ca7000b51f372ca70000500006ca7000b51f37c4be000a900000303000b5def72ca7000b500f92ca7
noncomputable def c1498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 781264078014) c1498trl c1498trr
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25349834325) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 5 0x1f37ce6f7cdef7c0037c0007c00f9b1f37be6f7bdef7b0001b00f96e6f8cdef8c1f2cc0000300000), (unpackWindows 4 4 5 0xb5016a90000500000), c1498t⟩
theorem c1498tll_closed : every (GhostNGram.checkLocal c1498M c1498S 3) c1498tll.values = true := by
  decide +kernel
theorem c1498tlr_closed : every (GhostNGram.checkLocal c1498M c1498S 3) c1498tlr.values = true := by
  decide +kernel
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 3) c1498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3851993729) c1498tll c1498tlr (by decide +kernel) c1498tll_closed c1498tlr_closed
theorem c1498trl_closed : every (GhostNGram.checkLocal c1498M c1498S 3) c1498trl.values = true := by
  decide +kernel
theorem c1498trr_closed : every (GhostNGram.checkLocal c1498M c1498S 3) c1498trr.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 3) c1498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 781264078014) c1498trl c1498trr (by decide +kernel) c1498trl_closed c1498trr_closed
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 3) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25349834325) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 14701181217
noncomputable def c1499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f100c37fc31003c4c0f10f0c73c31000c0f030030c4fc31
noncomputable def c1499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fcc0fc303ecc0f8f0030cc08f302f0c3430cdcc337f302
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1499t⟩
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tl.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tr.values = true := by
  decide +kernel
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 14701341217
noncomputable def c1500tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3100cc73c31f30c43c313f0c40c31c30c73030000c030303c0c0cc31
noncomputable def c1500tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c30d00337030dc03c4030d30c34f331fccc4333130cc7c331cccc400f1
noncomputable def c1500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c1500tll c1500tlr
noncomputable def c1500trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c23c30bc0c2fcc08c0c20c3083302ccc0830cd30337c0cdcc334f302
noncomputable def c1500trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0fcc03f000ff003ff00fc3003cc00fc03ec00f8c03e0c0f8f003
noncomputable def c1500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c1500trl c1500trr
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1500t⟩
theorem c1500tll_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tll.values = true := by
  decide +kernel
theorem c1500tlr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tlr.values = true := by
  decide +kernel
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c1500tll c1500tlr (by decide +kernel) c1500tll_closed c1500tlr_closed
theorem c1500trl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500trl.values = true := by
  decide +kernel
theorem c1500trr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500trr.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c1500trl c1500trr (by decide +kernel) c1500trl_closed c1500trr_closed
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 14702621217
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff30ffc330ffc033cc8c3e3cfbf03
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 14702781217
noncomputable def c1502tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x57c1505357b5f05414d400041505150001654145400002b65150000000ca040002a0a281000000006000598000a987b660002a6000056ca281
noncomputable def c1502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x57aa0a6c17b5ea829b04002d6ca83d2bdb5b2a0f5af6d6ca83d000aa82a0f4af6aa0a83d7b5f65414d405782b65357b5e0ad94d5af6aa0a83d
noncomputable def c1502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23581754677) c1502tll c1502tlr
noncomputable def c1502trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1af6c1507aa000b6541ea8002800048e000b0541ea8af6c1507aa6bda0056d3405780156d97b5f5b29b040028015b4d2bda0056d35ed780156d9
noncomputable def c1502trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaf680069a76bda001a69c05480003037b520000c0c00280069a76bda0ad9ea8af680004d66bdb6541ea800282b67aa2bda0ad9ea9af680004d6
noncomputable def c1502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753457760170) c1502trl c1502trr
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23579109057) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xad800ad95082a15b295050000), (unpackWindows 6 3 5 0x1ed780af6bda57b40028000), c1502t⟩
theorem c1502tll_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tll.values = true := by
  decide +kernel
theorem c1502tlr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tlr.values = true := by
  decide +kernel
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23581754677) c1502tll c1502tlr (by decide +kernel) c1502tll_closed c1502tlr_closed
theorem c1502trl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trl.values = true := by
  decide +kernel
theorem c1502trr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trr.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753457760170) c1502trl c1502trr (by decide +kernel) c1502trl_closed c1502trr_closed
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23579109057) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 14702941217
noncomputable def c1503tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15ae739cd4ad6b9ce735000147394540000274515000ae739cd400039ca28100013a28a05ad880009980000000060005880009980000000ca0400039ce515
noncomputable def c1503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b5a09d1cd40028013a456b5b3a39cd405682747352b5a09d1cd4002ce8e735015b3a39cd4ad6d1ce735000b4739cd4056d1ce7356b5b4739cd4ad6ce8e735
noncomputable def c1503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844346414901) c1503tll c1503tlr
noncomputable def c1503trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b5b4739ae8056ce8e6ba6b5ae739ae8056d1ce6ba2b5b4739ae800282746aa015ae739ae8002b9ce6aa6b5a004e914002800048e000b4739aa8ad6b9ce6ba
noncomputable def c1503trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b5a001a29dad680068a701520000c0dad48000303000a001a29dad680004ce015a004db49ad682746ba6b5b3a39ae8ad682746ba2b5a0001339ad680136d2
noncomputable def c1503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744856544954) c1503trl c1503trr
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744774253125) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x13a00139d1d4739ce70000), (unpackWindows 5 3 5 0x35ad2b5a02b40028000), c1503t⟩
theorem c1503tll_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tll.values = true := by
  decide +kernel
theorem c1503tlr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tlr.values = true := by
  decide +kernel
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844346414901) c1503tll c1503tlr (by decide +kernel) c1503tll_closed c1503tlr_closed
theorem c1503trl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trl.values = true := by
  decide +kernel
theorem c1503trr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trr.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744856544954) c1503trl c1503trr (by decide +kernel) c1503trl_closed c1503trr_closed
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744774253125) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 14703101217
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff30ffc330ffc033cc8c3e3cfbf03
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 14703741217
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cffcc3ff0cc3f03fbc033cc8c3e3cfbf03
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 14701349217
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0c30c303f003f8303e00cf8f00303c0830cd00f3430f0000c0f030003c403c2
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 14701829217
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3430203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcfc3ff0cc3ffc0ccc30cf8f3ef00fcc3
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 14703429217
noncomputable def c1508tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc03cf03f3c033f00c3c0f0f0000c0f030fc0c00cf0
noncomputable def c1508tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcd3ff3403cd0cf340fcd00fc430cd3ffc3fff0003c4f0cd
noncomputable def c1508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1508tll c1508tlr
noncomputable def c1508trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c30f30c3cfe3c00c30c303cf83f3e0c0f8033e0ccf830fe
noncomputable def c1508trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fcfc033f0ccfc0f3f3ff0c303f0cf0cf3c30ff0cf03f
noncomputable def c1508tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64707) c1508trl c1508trr
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1508t⟩
theorem c1508tll_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tll.values = true := by
  decide +kernel
theorem c1508tlr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tlr.values = true := by
  decide +kernel
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1508tll c1508tlr (by decide +kernel) c1508tll_closed c1508tlr_closed
theorem c1508trl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508trl.values = true := by
  decide +kernel
theorem c1508trr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508trr.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64707) c1508trl c1508trr (by decide +kernel) c1508trl_closed c1508trr_closed
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 14703589217
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3433203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcfc3ff0cc3ffc0ccc30cf8f3ef00fcc3
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 14703749217
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33203c83cd03c4ccd3f37cf03fc3f3000c3c3033c3ff0
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3f0ffc330fff03330cf3e30f833ef00fcc3
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 14703909217
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33230f83cd03c4ccd3f37cf03fc3f3000c3c3033c3ff0
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfffc3f30cfc330fff03030fc033cf80030c0ccc3
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 14700933277
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f80fef00c0f100c3c300f30cfd
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 14700933457
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0f100c3c300ff0cfd
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 14700933477
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f8c3e33fbc0333f7ffc03c43fc00c3c303ff3cfd
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 14700949237
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f7c0c00c3030f0c00f1
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef0f83fe3ffbc03
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 14700949297
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0c3fc03fef000cf003003c430fd000c0f0303c030303e
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 14700949337
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff30f83fef00fc0c03c400c00c3c303030cfd
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 14700949357
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef00cc3d33f7c0c00c3c3003c4c3e
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 14700949377
noncomputable def c1519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fef00cc3f03c4cfd00c3c30f030c3e
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1519t⟩
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  decide +kernel
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 14700949397
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fef00cc3f03c4cfd00c3c30f030c3e
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 14700949437
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff00cffefff8c3f30f8cfdf3f7c3c00c3c3003c43fe
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 14700949497
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff00cffefff8c3f30f8cfdf3f7c3c00c3c3003c43fe
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 14700949537
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef00c3fe30f8cfe3ff8c3f
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 14700949557
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fef00cc3f03c4cfd00c3c30f0f0c3e
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 14700949577
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbcfd30f80f100c3c30f0f0cfd
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc030ff8ffefff8c3f
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 14700949597
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fef00cc3f03c4cfd00c3c30f0f0c3e
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 14700957257
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff4cfd0ff733d03c703dc3f4ccc3fc3ff033c0030f0c3f30f3c0fcc
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0cfcf3fff0c3c33f0cc3f330c303fc0c00330f8f3ef00fcc3
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 14700957277
noncomputable def c1528tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cffc0ff300cfc333f0cf0c0fc30000c330303c0c33f30
noncomputable def c1528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e330f80ffd33ff4c03e0c3f4ccfd0f33000f1303f43cfd
noncomputable def c1528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1528tll c1528tlr
noncomputable def c1528trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff030cf0cfc0303c0f3f033c00c0c0333cf80003cc00f3c03
noncomputable def c1528trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c3f03cfccf3f300fc303f03f0c3fc3cff0ccc3f
noncomputable def c1528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209859) c1528trl c1528trr
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1528t⟩
theorem c1528tll_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tll.values = true := by
  decide +kernel
theorem c1528tlr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tlr.values = true := by
  decide +kernel
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1528tll c1528tlr (by decide +kernel) c1528tll_closed c1528tlr_closed
theorem c1528trl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528trl.values = true := by
  decide +kernel
theorem c1528trr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528trr.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209859) c1528trl c1528trr (by decide +kernel) c1528trl_closed c1528trr_closed
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 14700957477
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffc3ef00fc3ff3f40f133f4cfc00c3c30f3f0c3e
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 15981765337
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0230fbc03f033c3100c000c30300f1
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 15981765377
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f300cc3ef0fbc03f00bc3103c7c0c00c0c0c30c403e
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 15981765577
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef00c0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 15982621217
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x49986152d6e000e47400031f26150000f930a04000330c2810000f7c9854058bdef7c801623931f80058c98f7c800000000602b7380001800162c7bdf200000003281
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x156000100c0028008aaf000ac7ca2c8002bdf28b2000b26622c805a807265d2d6e0000e08002bdef945000b263e514002b1ef945000a3933154002800058e
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293411745) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24cc3df263e401c9ef7b1ef931e39300018000), (unpackWindows 4 3 5 0x2d6e02d40028000), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293411745) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 15982629217
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8ccdf337c3203c4cf100c3c30f0c7cf1
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f330fcc33cfbf3ef00cc3f
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 15982637217
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c3c30f0c4cf1
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f30fbc3ef00fc3f
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 15982701217
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c43f100c3c30f0c7c3d
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff30ffc3ff3fcffef0c8c3e33fbc03
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 15982709217
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc03
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 15982717217
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffc0330fc3fff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 15983365337
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c7f0323ccc4f0313f0c4ff313cf30f0cc3f330330c000c00c0c0fc30ffcc
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc3c3f3cc0cf0033f00cff030c0fbf3f2fffcbf0f2fcccbff32ff3c83c3e
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 15983365377
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf1f0c8c3ef0c40f100c0cccf330cf1
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f330fcc33cfbf3ef00cc3f
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 15983365397
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff0fbc03f0ffc3233c7cf1f0c40303333ccc03c4c3e
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 17261765337
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0f100c000c3033c02
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 17261765377
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc0300f8c3ef00c0023008c0c00c000c03c7c02
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 17261765537
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc0330ffc3ff3f8ffe30fbc3e33fbffe
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 17261765577
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00fc0200c0c3c03c4c3e
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 17262621217
noncomputable def c1546tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330d03c3400f103034030dfffc000313cfc3f3f03ffc00c31
noncomputable def c1546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1546tll c1546tlr
noncomputable def c1546trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c8fc323ff3430323c0c833cd3cf343ccd0c334f0cd3f3343fcd
noncomputable def c1546trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fcfc033cc0cff030c0f83c3e3ccc83f323fcc8f003
noncomputable def c1546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1546trl c1546trr
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1546t⟩
theorem c1546tll_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tll.values = true := by
  decide +kernel
theorem c1546tlr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tlr.values = true := by
  decide +kernel
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1546tll c1546tlr (by decide +kernel) c1546tll_closed c1546tlr_closed
theorem c1546trl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546trl.values = true := by
  decide +kernel
theorem c1546trr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546trr.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1546trl c1546trr (by decide +kernel) c1546trl_closed c1546trr_closed
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 17262701217
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3ff0ffcff3ffbffef0f8cfef3fbc03
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 17262709217
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc033ffbffe30ffc3ef0c8c3e33f4030f0c00f1f3f43fe
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 17262717217
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffcfef00fc3f30fbcfdf0c80f100c3c3033f4cfe
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 17263365337
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc8fcc00c030c33300f1
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfffc330fff0330f8f3ef00fcc3
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 17263365377
noncomputable def c1551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c7ccc00c00f033303cc
noncomputable def c1551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33effc8c3ef0fbcf20ccbf3233c8ff2
noncomputable def c1551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1551tll c1551tlr
noncomputable def c1551trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00ff03330cffefcf8cfef3fbffe
noncomputable def c1551trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33fff0cc3ff0fcf3f
noncomputable def c1551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c1551trl c1551trr
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1551t⟩
theorem c1551tll_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tll.values = true := by
  decide +kernel
theorem c1551tlr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tlr.values = true := by
  decide +kernel
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1551tll c1551tlr (by decide +kernel) c1551tll_closed c1551tlr_closed
theorem c1551trl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551trl.values = true := by
  decide +kernel
theorem c1551trr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551trr.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c1551trl c1551trr (by decide +kernel) c1551trl_closed c1551trr_closed
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 17263365537
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3ff0ffcff3ffbffef0f8cfef3fbc03
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 17263365577
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff00cffefff8c3ff0fbc3230fbcfc00c0cfc03c43fe
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 21100805237
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc03033003000300f1
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 21100813257
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0303c4030033000d
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 21100853257
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0303c4030033000d
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 21100813277
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1c3c7ccc03c43f1c333cf003330f000c00f033c0ccc
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f00fcc03f00f03f33fb03e30fbfcdcf34fcd00fbcfe
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 21100853277
noncomputable def c1558tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc0f3c000cc0c33030f0000c00f30003c00cf0
noncomputable def c1558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf8c03e0c0f803cd003c40cf100fc4003e
noncomputable def c1558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c1558tll c1558tlr
noncomputable def c1558trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0cf0030cf0c30030fcf830fe0f3fb3003
noncomputable def c1558trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfccf3f0fcfcf03f000fcc03f0c0fc0f3f
noncomputable def c1558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c1558trl c1558trr
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1558t⟩
theorem c1558tll_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tll.values = true := by
  decide +kernel
theorem c1558tlr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tlr.values = true := by
  decide +kernel
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c1558tll c1558tlr (by decide +kernel) c1558tll_closed c1558tlr_closed
theorem c1558trl_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558trl.values = true := by
  decide +kernel
theorem c1558trr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558trr.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c1558trl c1558trr (by decide +kernel) c1558trl_closed c1558trr_closed
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 21100893277
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1c3c7ccc03c43f1c333cf003330f000c00f033c0ccc
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f00fcc03f00f03f33fb03e30fbffdcff4ffd00fbcfe
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 21100805337
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffc03fc0fcc303c4c3e00c03300330f3e
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 21101765357
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300833103c40cc00c000c0c30031
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330ffc033308c3e3cfbf03
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 21103365357
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff230fbc030cc40f100c00cc0f30cf2
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 21103685357
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc0330f83fe30fc0f133c83cc00c00cc0cc4ff2
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 21100965377
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf830230f833e33300f100c00f003303f1
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcc3f00ff03330cc3f
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 21101125377
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0303c40300330302
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 21101285377
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3e030803e30f80f10fc40cc00c00f03330302
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfccc3f30cf03300fc03fc0c03f
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 21101445377
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f030c303fc0fcc3000cc3e3cf80f100c00cc0c0bc03
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 21101765377
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffc03fc0fcc30c08c3e00c00cc03c4f3e
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 21102085377
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c30230f80f100c00cc0008f3e
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 21102245377
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30cc3e3cf80f100c00cc0c08003
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 21102725377
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f833e0fc433230fbccc03c40cc00c00f03330cf1
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ffc0ccc3fcf8cfef00fcc3
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 21102885377
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f833e0cc8cf230fbccc03c40cc00c00f033303f1
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ffc0ccc3fcf8cfef00fcc3
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 21103045377
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf833230f833e33300f100c00f003303f1
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcc3f00ff03330cc3f
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 21103365377
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf833230f833e33300f100c00f003303f1
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcc3f00ff03330cc3f
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 21103525377
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffc03fc0fcc30cc8c3e00c00cc03c4f3e
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 21103685377
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc330f80f20fc80f100c00cc0cc8f3e
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 21103845377
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f030c303fc0fcc3000cc3e3cf80f100c00cc0ccbc03
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 21100805397
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0c0ff03f30cf3e000c0f100c00cc30fbc03
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 21100869437
noncomputable def c1579tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1579tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ccdf337ffc33f3cfc3ff00f1
noncomputable def c1579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1579tll c1579tlr
noncomputable def c1579trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc33ffbc03fc0ff3e30f833e3cf8cfe
noncomputable def c1579trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3f3f0ffc330fc33f
noncomputable def c1579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1579trl c1579trr
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1579t⟩
theorem c1579tll_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tll.values = true := by
  decide +kernel
theorem c1579tlr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tlr.values = true := by
  decide +kernel
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1579tll c1579tlr (by decide +kernel) c1579tll_closed c1579tlr_closed
theorem c1579trl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579trl.values = true := by
  decide +kernel
theorem c1579trr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579trr.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1579trl c1579trr (by decide +kernel) c1579trl_closed c1579trr_closed
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 21100949437
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3ffbffef3f4c3e0ffbc03
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 21100813457
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f30f8c0df037c3e33c7cfc03c40fc00c303033f3cf1
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 21100869457
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc0330f8cfef00fc0d0fc4c0d33f003003c00fc03c403e
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 21100949457
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00cc3d00c00fc03c4c3e
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 21100805477
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc3f03c403003f0c3e
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 21100805497
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc3f03c403003f0c3e
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 21100805537
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffc0333f8ffe30fc3f13ff00f133f00300fc00fc0ff0c3e
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 21100965577
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0303c403003f03c2
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 21101285577
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00c3c200c00fc03c4c3e
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 21101445577
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e33f80f10fc43c233f03fc00c03f003f0ffc
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3ffbc0330fccff
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 21101765577
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcc3f00ff03ff0c3c230f80fc00c033003c4f3e
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 21102085577
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc330f83020f080f100c00fc0008f3e
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 21102245577
noncomputable def c1592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30c303fc0ffc3000cc3e3cf80f100c00fc0f0bc03
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1592t⟩
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  decide +kernel
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 21102565577
noncomputable def c1593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc0330f83fe30fcffc03c4cfc00c00fc0ff03f2
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1593t⟩
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  decide +kernel
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 21102885577
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c43f230f83fc00c00fc33f0ffc
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f3ffbc0330fccff
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 21103045577
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc0330fccff03c43f200c00fc0ff0c3e
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 21103365577
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f10fc43f233f03fc00c03f003f0ffc
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f0ff8ffef00fc3f
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 21103525577
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43f10fc83fc00c00fc33f0ffc
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f0ff8ffef00fc3f
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 21103685577
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0303c403003f03f2
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 21103845577
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fff0cc3ff30c303fc0c3c3000cc3e3cf80f100c00fc0fcbc03
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 21100805597
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0f0ff03f30ffc3f00cf3e000c0f100c00fc30f8303
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 22380853217
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffc03fc0fcc30334c3e00c033003c4f3e
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 22381829217
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffc03fc0fcc30c08c3e00c00f10334f3e
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 22383429217
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf833230f833e0fc40cd00c00f003c4ccd
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcc3f00ff03330cc3f
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 22381909217
noncomputable def c1604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcc3f00ff03ff0c3c230f80f100c033003f4f3e
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1604t⟩
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  decide +kernel
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 22383509217
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83fd3ff43f20fc40fd00c03f003c4cfd
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f0ff8ffef00fc3f
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 23660805217
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc3f30f803003c40fe
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 751373377
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cc30f33c0c8303e00cf830cc003c7c00c000c3f0303c030f0cd
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 16108813537
noncomputable def c1608tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc0f3f0fcfc00ff03c3c3f0f0000c3c030fc0c033f0
noncomputable def c1608tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c40ffc33ff3cffc00ff0c3fcf00f0c0fcf03f3c3fc
noncomputable def c1608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1608tll c1608tlr
noncomputable def c1608trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff34f3cdfcf340fcd3c337f0cdfc3c40ff1fc03433cd
noncomputable def c1608trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffff0333c3fcf3ff0cff83ffefff34303efc0f8f033
noncomputable def c1608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1608trl c1608trr
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1608t⟩
theorem c1608tll_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tll.values = true := by
  decide +kernel
theorem c1608tlr_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tlr.values = true := by
  decide +kernel
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1608tll c1608tlr (by decide +kernel) c1608tll_closed c1608tlr_closed
theorem c1608trl_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608trl.values = true := by
  decide +kernel
theorem c1608trr_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608trr.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1608trl c1608trr (by decide +kernel) c1608trl_closed c1608trr_closed
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 9708813597
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0dffc4c0d0fc4cf1f3c4ff1f0f30f0c0f3c3000c303003c00f1
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff3cfc3333cfc0f33f8c3ef0f8ccd3c37f0df337cfe
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 10988813597
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcf3333fc333cfbf3e33ccc3e3337ccdf0f0030f0c303c03c433e
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 23788813597
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffcf333ffc333ffbffe33ccc3e3337ccdf0f0030f0c303c03c43fe
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 749781397
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0340f1c3c400d003300c00c0c30f0c0031
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330ccc02c334ccdf334c3e
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 749781577
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2efe000050d015a000f89400000032816f140000a05fc500002812b780001435fc50006894015a68d27c2efc800018000000000600ad480001806f14001a2515779a349f0
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56800048355de000326eefe00d1a2a000a0001a38ade00d1a2ad2ae0019f1afa500d1bd155de000f99557d1a3454dd2af1a4f4f405d1a3454d2e940346f478a28000302
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745094453) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x346803440030000), (unpackWindows 13 3 5 0x5dfc2b78abe805d695755de02b5fc5378abe945d280028000), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745094453) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 8430261217
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c7cf1f0c003100c303030c00f1
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc3ef0cc00ff334c0203370cd3334c3e
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 23790261217
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33700cdf0337c00d00037000d0033400f1000c70031cc3c00030fc0c030f0fc3c300f1
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f3cccc003fc0cccf03300ccfc333f030800c2c0308f3cdc0f37c3cd0c008303e
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fcc00), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 751381337
noncomputable def c1616tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0033000c30033c330c0cc0c33000033f030cc0c0f030f00c00030c00c0c0300c0c00330
noncomputable def c1616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f1cc3c4f0f1f03c700f1303c430f1c00c700cc000c7f00ccc030f00c0033000f1
noncomputable def c1616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c1616tll c1616tlr
noncomputable def c1616trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc334c0cdf033400cd30037c00dc0334000d3f3c7fcf10f3c70cf1333c7ccf1cf3c7000d
noncomputable def c1616trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f3fc0ccf0f3fccfb333e3ccf8f033fc0fb303e3c0f830323c337f0cd0c0f8333e
noncomputable def c1616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1616trl c1616trr
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1616t⟩
theorem c1616tll_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tll.values = true := by
  decide +kernel
theorem c1616tlr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tlr.values = true := by
  decide +kernel
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c1616tll c1616tlr (by decide +kernel) c1616tll_closed c1616tlr_closed
theorem c1616trl_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616trl.values = true := by
  decide +kernel
theorem c1616trr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616trr.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1616trl c1616trr (by decide +kernel) c1616trl_closed c1616trr_closed
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 751381377
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15a000f896cfc8003e252b7800014373c500002810000000ca05f9e000050db3f278567c33c50007814015a78567c1f94800018000000000600ad480001806f14001e051bc50000281
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x568000483b3f2000120cade00f0aaa000a0001a395678000c9e7e7803c2aa9fa500f0b55559f0acf596cfd1e1554dd2ac001df0405d1e1554d2e9403c2d578a28000382
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741031221) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c2a03c00038000), (unpackWindows 14 3 5 0x1f9e15bcb3f402eacfce956559e02b73c5378a7e945d280028000), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741031221) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 751381397
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc33400d03c70f1c0340ccc330cf000c3c30f3c0031
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33f0cc333cccffcd30cb3cdf3343cd3f34c3e
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 4591701217
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f33703230cb0f1c03403100c3c3003c4ccd
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33303f3fe3ffb0fe30f80fe0ffbffe
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 9711861217
noncomputable def c1620tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc703100c3c3000c4331
noncomputable def c1620tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d0c3730d3c34c0d0fc73f1c037c0d
noncomputable def c1620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1620tll c1620tlr
noncomputable def c1620trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffeffc8c3e33fbcf2f334c3233c8ff2
noncomputable def c1620trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccff03c0cfc33c3cf
noncomputable def c1620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1620trl c1620trr
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1620t⟩
theorem c1620tll_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tll.values = true := by
  decide +kernel
theorem c1620tlr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tlr.values = true := by
  decide +kernel
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1620tll c1620tlr (by decide +kernel) c1620tll_closed c1620tlr_closed
theorem c1620trl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620trl.values = true := by
  decide +kernel
theorem c1620trr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620trr.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1620trl c1620trr (by decide +kernel) c1620trl_closed c1620trr_closed
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 12271861217
noncomputable def c1621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cd003700dc33403103c4cf000c3c30f3c30f1
noncomputable def c1621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfccccf33fcccc3ef0cffcdcf34fcd30c8333
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1621t⟩
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tl.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tr.values = true := by
  decide +kernel
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 22511861217
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373f13fc7ff103c70f100c3c3000c43f1
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0cfc3f03fccfef334c3230fbcfe
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 4591397217
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3337ccd3fc43f1cfc7ff103c4cf0f3c00f000c3c30c3c30f1
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc03cc33f0cfc0f33f803e30f80323f37fcdc0cbcfe
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 4591717217
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233c80f2c3cbcf200c8ccdf3340f100c3c30c3c7032
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf303fc33c03cccffffb3fe3ffb0fec0f8c3e0ff8c33
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 10991717217
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e30cbc3200f8ccd00c3c3003c7ccd
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303cc3303f8cfef3fbc33
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 21228837257
noncomputable def c1626tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c1626tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d03373f13fc7ff103c70f1f330fccff303f1
noncomputable def c1626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1626tll c1626tlr
noncomputable def c1626trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8c3e33fbcfecf34fcd3337ccd0f37fcd
noncomputable def c1626trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0fff3fff0fc0fff0cc03fc0ff0ff
noncomputable def c1626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1626trl c1626trr
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1626t⟩
theorem c1626tll_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tll.values = true := by
  decide +kernel
theorem c1626tlr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tlr.values = true := by
  decide +kernel
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1626tll c1626tlr (by decide +kernel) c1626tll_closed c1626tlr_closed
theorem c1626trl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626trl.values = true := by
  decide +kernel
theorem c1626trr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626trr.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1626trl c1626trr (by decide +kernel) c1626trl_closed c1626trr_closed
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 21228837277
noncomputable def c1627tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc0f330ccffc00cc33303f0cfc0cf000c3c30f3c0ff0
noncomputable def c1627tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cdffc4ccdf3343f1cfc40f13f33fccc3c4ff1
noncomputable def c1627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1627tll c1627tlr
noncomputable def c1627trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffef3f83fecff80fec3fb03eff3403e30f8cfe
noncomputable def c1627trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3ff0cf03ff0fccff
noncomputable def c1627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1627trl c1627trr
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1627t⟩
theorem c1627tll_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tll.values = true := by
  decide +kernel
theorem c1627tlr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tlr.values = true := by
  decide +kernel
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1627tll c1627tlr (by decide +kernel) c1627tll_closed c1627tlr_closed
theorem c1627trl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627trl.values = true := by
  decide +kernel
theorem c1627trr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627trr.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1627trl c1627trr (by decide +kernel) c1627trl_closed c1627trr_closed
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 21228837357
noncomputable def c1628tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3333cccffc33f03fc0c0cf3c30f033c3c3000c0c3003c03f0
noncomputable def c1628tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc3430d003700dcc373f13fc70f1ff300f10fc7ff1
noncomputable def c1628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1628tll c1628tlr
noncomputable def c1628trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe00cfcfe30f8cfe3ffb3cd3f37ccdc334ccd0f37fcd
noncomputable def c1628trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ffffffcff03ff0ff0ffc03fc0fc3f303cf0f3cfcfc3f
noncomputable def c1628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1628trl c1628trr
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1628t⟩
theorem c1628tll_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tll.values = true := by
  decide +kernel
theorem c1628tlr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tlr.values = true := by
  decide +kernel
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1628tll c1628tlr (by decide +kernel) c1628tll_closed c1628tlr_closed
theorem c1628trl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628trl.values = true := by
  decide +kernel
theorem c1628trr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628trr.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1628trl c1628trr (by decide +kernel) c1628trl_closed c1628trr_closed
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
