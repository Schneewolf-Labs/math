import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c1567M : Machine 4 := unpackMachine4 1326701447
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7ff130f73f1f0c43f13fc7031cff0031c0f0000c003c00c3f0c31
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33cffe33fbcfefff8c323ff7ffd0ff70fd33f7cfdcff7c32
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 1326701527
noncomputable def c1568tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc0f0f03f0c0f3300fcc0fc003c0c000003c0003c000f0c0
noncomputable def c1568tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3cffcf3f03cf0cf3f33c3ff03ffc0fcf000fc0f3f03c03c
noncomputable def c1568tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62400) c1568tlll c1568tllr
noncomputable def c1568tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcf3ff033fc3cff3f3fc3f3f3fcfc3c3f3f0fcf33f3c3fc
noncomputable def c1568tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc7f33103cc4ff313c0c7f0313fff3fffc000c4f331
noncomputable def c1568tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1568tlrl c1568tlrr
noncomputable def c1568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c1568tll c1568tlr
noncomputable def c1568trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3d003f7f33d0fcf4ff3dfc0f4333d03fc4303d3c0f4f33d
noncomputable def c1568trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff403fd0cff4f3fd0f3f4fcfd3c3f7f0fd033f7fcfd
noncomputable def c1568trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1568trll c1568trlr
noncomputable def c1568trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff2fffcbfcf20cfcbf3f20c0cbf0320fff4fffdffff7f0f2
noncomputable def c1568trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cf0cf3f33cf3cf3c03cf30f0f3f833fe0fff8ff0f
noncomputable def c1568trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1568trrl c1568trrr
noncomputable def c1568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1568trl c1568trr
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1568t⟩
theorem c1568tlll_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tlll.values = true := by
  decide +kernel
theorem c1568tllr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tllr.values = true := by
  decide +kernel
theorem c1568tll_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62400) c1568tlll c1568tllr (by decide +kernel) c1568tlll_closed c1568tllr_closed
theorem c1568tlrl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tlrl.values = true := by
  decide +kernel
theorem c1568tlrr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tlrr.values = true := by
  decide +kernel
theorem c1568tlr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1568tlrl c1568tlrr (by decide +kernel) c1568tlrl_closed c1568tlrr_closed
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c1568tll c1568tlr (by decide +kernel) c1568tll_closed c1568tlr_closed
theorem c1568trll_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trll.values = true := by
  decide +kernel
theorem c1568trlr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trlr.values = true := by
  decide +kernel
theorem c1568trl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1568trll c1568trlr (by decide +kernel) c1568trll_closed c1568trlr_closed
theorem c1568trrl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trrl.values = true := by
  decide +kernel
theorem c1568trrr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trrr.values = true := by
  decide +kernel
theorem c1568trr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1568trrl c1568trrr (by decide +kernel) c1568trrl_closed c1568trrr_closed
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1568trl c1568trr (by decide +kernel) c1568trl_closed c1568trr_closed
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 1326701547
noncomputable def c1569tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x155a540000aad2810000dbb4a04b195db77b42c6556dded32b95db77b400000008a04b1900557b42c640000c232b900557b48e5200004000000000100015200004017948000100cae40000c232b955b77b4
noncomputable def c1569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1622abf3257958aafcc98e562abf3263958006cc9000adbb6f157958006cc90162001b324b1cb6edbad2c722ab6eb72bcb6edbad2c72000aa940005db7695000a000aa972bc8002aa5caf22ab6eb40028aadbc5
noncomputable def c1569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89880213) c1569tll c1569tlr
noncomputable def c1569trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb56de2d8b1c800049a000a01562d8002800048a8e5776ddb94058ddb76e5caf20001268058d5b76e55e5756ddb96395d5b76e58e560155b96395b6efcc90162dbbf32579580556e501620155b95795ddb76e5
noncomputable def c1569trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x58b6ed95f5e56dbb657e395b6ed95f8e562ab657c05880029575e562ab657c0588aad95f5e56000a55f2bcddb75be2c7376dd6fb2bcd5b75becaf201556f8b1c80555be2c7356dd6fa3958002957
noncomputable def c1569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769358006) c1569trl c1569trr
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620736670921) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176deadb80556dda2ab40010000), (unpackWindows 7 3 5 0x58e72bc80b18e56bcac0028000), c1569t⟩
theorem c1569tll_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tll.values = true := by
  decide +kernel
theorem c1569tlr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tlr.values = true := by
  decide +kernel
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89880213) c1569tll c1569tlr (by decide +kernel) c1569tll_closed c1569tlr_closed
theorem c1569trl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569trl.values = true := by
  decide +kernel
theorem c1569trr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569trr.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769358006) c1569trl c1569trr (by decide +kernel) c1569trl_closed c1569trr_closed
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620736670921) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 1326701567
noncomputable def c1570tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fcf3f303c0003000f003c3c
noncomputable def c1570tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f43f100c4c31f0c4c3d
noncomputable def c1570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1570tll c1570tlr
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33cffe33fbcfefff8ff233cbcf230c83fd3ff7ffdf0cbff2
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1570t⟩
theorem c1570tll_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tll.values = true := by
  decide +kernel
theorem c1570tlr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tlr.values = true := by
  decide +kernel
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1570tll c1570tlr (by decide +kernel) c1570tll_closed c1570tlr_closed
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 2606701207
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f4f3f1fcfc7c03100000f000000c403f1
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03ff0fe3c03f3032003f7c0fd0c0c830fe
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 3950701207
noncomputable def c1572tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f0c40f1c3c4031c0c4c000003000f000c31
noncomputable def c1572tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7c3d03f70fd00f703dcfc4ff1ffc4c3d
noncomputable def c1572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1572tll c1572tlr
noncomputable def c1572trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe33fb03e30fbc3ec0c8c32cff4ffdfff7c32
noncomputable def c1572trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf300fc03cff8ffefff8c0f
noncomputable def c1572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1572trl c1572trr
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1572t⟩
theorem c1572tll_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tll.values = true := by
  decide +kernel
theorem c1572tlr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tlr.values = true := by
  decide +kernel
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1572tll c1572tlr (by decide +kernel) c1572tll_closed c1572tlr_closed
theorem c1572trl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572trl.values = true := by
  decide +kernel
theorem c1572trr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572trr.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1572trl c1572trr (by decide +kernel) c1572trl_closed c1572trr_closed
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 4014701207
noncomputable def c1573tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1573tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1573tll c1573tlr
noncomputable def c1573trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc3ec3f8cfe30cb03e3ff7ffdc0c8c3e
noncomputable def c1573trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff00cc0f3ffbffe300fc0f
noncomputable def c1573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1573trl c1573trr
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1573t⟩
theorem c1573tll_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tll.values = true := by
  decide +kernel
theorem c1573tlr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tlr.values = true := by
  decide +kernel
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1573tll c1573tlr (by decide +kernel) c1573tll_closed c1573tlr_closed
theorem c1573trl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573trl.values = true := by
  decide +kernel
theorem c1573trr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573trr.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1573trl c1573trr (by decide +kernel) c1573trl_closed c1573trr_closed
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 4078701207
noncomputable def c1574tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1574tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1574tll c1574tlr
noncomputable def c1574trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc3ec3f8cfe30cb03e3ff7ffdc0c8c3e
noncomputable def c1574trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff00cc0f3ffbffe300fc0f
noncomputable def c1574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1574trl c1574trr
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1574t⟩
theorem c1574tll_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tll.values = true := by
  decide +kernel
theorem c1574tlr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tlr.values = true := by
  decide +kernel
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1574tll c1574tlr (by decide +kernel) c1574tll_closed c1574tlr_closed
theorem c1574trl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574trl.values = true := by
  decide +kernel
theorem c1574trr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574trr.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1574trl c1574trr (by decide +kernel) c1574trl_closed c1574trr_closed
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 4142701207
noncomputable def c1575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1575tll c1575tlr
noncomputable def c1575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe3ffb0fe33fbcfec0f8c3efff703230cbc3e
noncomputable def c1575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff00cc0f000f003300fc0f
noncomputable def c1575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1575trl c1575trr
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1575t⟩
theorem c1575tll_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tll.values = true := by
  decide +kernel
theorem c1575tlr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tlr.values = true := by
  decide +kernel
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1575tll c1575tlr (by decide +kernel) c1575tll_closed c1575tlr_closed
theorem c1575trl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575trl.values = true := by
  decide +kernel
theorem c1575trr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575trr.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1575trl c1575trr (by decide +kernel) c1575trl_closed c1575trr_closed
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 4334701207
noncomputable def c1576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1576tll c1576tlr
noncomputable def c1576trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc3ec3f8cfe30cb03e3ff7ffdc0c8c3e
noncomputable def c1576trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff00cc0f3ffbffe300fc0f
noncomputable def c1576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1576trl c1576trr
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1576t⟩
theorem c1576tll_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tll.values = true := by
  decide +kernel
theorem c1576tlr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tlr.values = true := by
  decide +kernel
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1576tll c1576tlr (by decide +kernel) c1576tll_closed c1576tlr_closed
theorem c1576trl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576trl.values = true := by
  decide +kernel
theorem c1576trr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576trr.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1576trl c1576trr (by decide +kernel) c1576trl_closed c1576trr_closed
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 4398701207
noncomputable def c1577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1577tll c1577tlr
noncomputable def c1577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8c3ef0fb0fe30c803e3ff7ffdc0cb03e
noncomputable def c1577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff00cc0f3ffbffe300fc0f
noncomputable def c1577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1577trl c1577trr
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1577t⟩
theorem c1577tll_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tll.values = true := by
  decide +kernel
theorem c1577tlr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tlr.values = true := by
  decide +kernel
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1577tll c1577tlr (by decide +kernel) c1577tll_closed c1577tlr_closed
theorem c1577trl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577trl.values = true := by
  decide +kernel
theorem c1577trr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577trr.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1577trl c1577trr (by decide +kernel) c1577trl_closed c1577trr_closed
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 4462701207
noncomputable def c1578tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1578tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1578tll c1578tlr
noncomputable def c1578trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfecffbc3ec3f8cfe30cb03efff4032c0c8c3e
noncomputable def c1578trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf003f00ffff8c03f00cc0f
noncomputable def c1578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1578trl c1578trr
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1578t⟩
theorem c1578tll_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tll.values = true := by
  decide +kernel
theorem c1578tlr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tlr.values = true := by
  decide +kernel
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1578tll c1578tlr (by decide +kernel) c1578tll_closed c1578tlr_closed
theorem c1578trl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578trl.values = true := by
  decide +kernel
theorem c1578trr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578trr.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1578trl c1578trr (by decide +kernel) c1578trl_closed c1578trr_closed
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 4590701207
noncomputable def c1579tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1579tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1579tll c1579tlr
noncomputable def c1579trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc3ec3f8cfe30cb03e3ff7ffdc0c8c3e
noncomputable def c1579trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff0ccc0f3ffbffe30cfc0f
noncomputable def c1579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1579trl c1579trr
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1579t⟩
theorem c1579tll_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tll.values = true := by
  decide +kernel
theorem c1579tlr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tlr.values = true := by
  decide +kernel
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1579tll c1579tlr (by decide +kernel) c1579tll_closed c1579tlr_closed
theorem c1579trl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579trl.values = true := by
  decide +kernel
theorem c1579trr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579trr.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1579trl c1579trr (by decide +kernel) c1579trl_closed c1579trr_closed
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 4654701207
noncomputable def c1580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf100c70310000c00f003c31
noncomputable def c1580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdc0f4c3d3fc7ff100f7c3d
noncomputable def c1580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1580tll c1580tlr
noncomputable def c1580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8c3ef0fb0fe30cbc323ff7ffdc0cb03e
noncomputable def c1580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff0ccc0f3ffbffe30cfc0f
noncomputable def c1580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1580trl c1580trr
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1580t⟩
theorem c1580tll_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tll.values = true := by
  decide +kernel
theorem c1580tlr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tlr.values = true := by
  decide +kernel
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1580tll c1580tlr (by decide +kernel) c1580tll_closed c1580tlr_closed
theorem c1580trl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580trl.values = true := by
  decide +kernel
theorem c1580trr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580trr.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1580trl c1580trr (by decide +kernel) c1580trl_closed c1580trr_closed
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 4718701207
noncomputable def c1581tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1581tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1581tll c1581tlr
noncomputable def c1581trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8c3ef0fb0fe30cbc323ff7ffdc0cb03e
noncomputable def c1581trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff0ccc0f3ffbffe30cfc0f
noncomputable def c1581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1581trl c1581trr
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1581t⟩
theorem c1581tll_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tll.values = true := by
  decide +kernel
theorem c1581tlr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tlr.values = true := by
  decide +kernel
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1581tll c1581tlr (by decide +kernel) c1581tll_closed c1581tlr_closed
theorem c1581trl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581trl.values = true := by
  decide +kernel
theorem c1581trr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581trr.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1581trl c1581trr (by decide +kernel) c1581trl_closed c1581trr_closed
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 4782701207
noncomputable def c1582tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1582tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1582tll c1582tlr
noncomputable def c1582trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc3ec3f8cfe30cb03e3ff7ffdc0c8c3e
noncomputable def c1582trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff0ccc0f3ffbffe30cfc0f
noncomputable def c1582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1582trl c1582trr
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1582t⟩
theorem c1582tll_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tll.values = true := by
  decide +kernel
theorem c1582tlr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tlr.values = true := by
  decide +kernel
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1582tll c1582tlr (by decide +kernel) c1582tll_closed c1582tlr_closed
theorem c1582trl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582trl.values = true := by
  decide +kernel
theorem c1582trr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582trr.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1582trl c1582trr (by decide +kernel) c1582trl_closed c1582trr_closed
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 4974701207
noncomputable def c1583tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1583tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1583tll c1583tlr
noncomputable def c1583trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc3ec3f8cfe30cb03e3ff7ffdc0c8c3e
noncomputable def c1583trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff0ccc0f3ffbffe30cfc0f
noncomputable def c1583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1583trl c1583trr
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1583t⟩
theorem c1583tll_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tll.values = true := by
  decide +kernel
theorem c1583tlr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tlr.values = true := by
  decide +kernel
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1583tll c1583tlr (by decide +kernel) c1583tll_closed c1583tlr_closed
theorem c1583trl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583trl.values = true := by
  decide +kernel
theorem c1583trr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583trr.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1583trl c1583trr (by decide +kernel) c1583trl_closed c1583trr_closed
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 5038701207
noncomputable def c1584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1584tll c1584tlr
noncomputable def c1584trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fbc3e03fb0fe30cb03e3ff7ffdc0c8c3e
noncomputable def c1584trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff0ccc0f3ffbffe30cfc0f
noncomputable def c1584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1584trl c1584trr
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1584t⟩
theorem c1584tll_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tll.values = true := by
  decide +kernel
theorem c1584tlr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tlr.values = true := by
  decide +kernel
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1584tll c1584tlr (by decide +kernel) c1584tll_closed c1584tlr_closed
theorem c1584trl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584trl.values = true := by
  decide +kernel
theorem c1584trr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584trr.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1584trl c1584trr (by decide +kernel) c1584trl_closed c1584trr_closed
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 5102701207
noncomputable def c1585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1585tll c1585tlr
noncomputable def c1585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfecffbc3ec3f8cfe00fb03efff703230c8c3e
noncomputable def c1585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf333fccf303fc0ffff8c33f0cc0cf
noncomputable def c1585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1585trl c1585trr
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1585t⟩
theorem c1585tll_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tll.values = true := by
  decide +kernel
theorem c1585tlr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tlr.values = true := by
  decide +kernel
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1585tll c1585tlr (by decide +kernel) c1585tll_closed c1585tlr_closed
theorem c1585trl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585trl.values = true := by
  decide +kernel
theorem c1585trr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585trr.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1585trl c1585trr (by decide +kernel) c1585trl_closed c1585trr_closed
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 5230701207
noncomputable def c1586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70310003c0000c43f1
noncomputable def c1586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c1586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1586tll c1586tlr
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cfcf3f0cff03c0cff33c00f000f0033ff8c3233fbcfefffb00f
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1586t⟩
theorem c1586tll_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tll.values = true := by
  decide +kernel
theorem c1586tlr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tlr.values = true := by
  decide +kernel
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1586tll c1586tlr (by decide +kernel) c1586tll_closed c1586tlr_closed
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 5294701207
noncomputable def c1587tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70310003c0000c43f1
noncomputable def c1587tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c1587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1587tll c1587tlr
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cfcf3f0cff03c0cff33c00f000f0033ff8c3233fbcfefffb00f
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1587t⟩
theorem c1587tll_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tll.values = true := by
  decide +kernel
theorem c1587tlr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tlr.values = true := by
  decide +kernel
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1587tll c1587tlr (by decide +kernel) c1587tll_closed c1587tlr_closed
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 5358701207
noncomputable def c1588tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1588tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1588tll c1588tlr
noncomputable def c1588trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe000ccfef3f8ffe30c8c3efff4032c0cbc3e
noncomputable def c1588trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3f3cff03c0cff00c00fc03f0cf
noncomputable def c1588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1588trl c1588trr
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1588t⟩
theorem c1588tll_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tll.values = true := by
  decide +kernel
theorem c1588tlr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tlr.values = true := by
  decide +kernel
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1588tll c1588tlr (by decide +kernel) c1588tll_closed c1588tlr_closed
theorem c1588trl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588trl.values = true := by
  decide +kernel
theorem c1588trr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588trr.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1588trl c1588trr (by decide +kernel) c1588trl_closed c1588trr_closed
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 5550701207
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c30320c3fbc00300fc4303d00000f000000c400fd
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 5614701207
noncomputable def c1590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f0c43f1cfc70310003c0000c4c31
noncomputable def c1590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd30f7c3d03f4cfd
noncomputable def c1590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1590tll c1590tlr
noncomputable def c1590trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033ffbffe000ccfefff4c32f0cbcfe
noncomputable def c1590trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cfcf3f0cfc03fc0f033fccf
noncomputable def c1590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1590trl c1590trr
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1590t⟩
theorem c1590tll_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tll.values = true := by
  decide +kernel
theorem c1590tlr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tlr.values = true := by
  decide +kernel
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1590tll c1590tlr (by decide +kernel) c1590tll_closed c1590tlr_closed
theorem c1590trl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590trl.values = true := by
  decide +kernel
theorem c1590trr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590trr.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1590trl c1590trr (by decide +kernel) c1590trl_closed c1590trr_closed
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 5870701207
noncomputable def c1591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1591tll c1591tlr
noncomputable def c1591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfe3ffbffe30fbc3e3ff7ffd30c8cfe
noncomputable def c1591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3f3cff03c0cff0cc00fc03f0cf
noncomputable def c1591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1591trl c1591trr
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1591t⟩
theorem c1591tll_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tll.values = true := by
  decide +kernel
theorem c1591tlr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tlr.values = true := by
  decide +kernel
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1591tll c1591tlr (by decide +kernel) c1591tll_closed c1591tlr_closed
theorem c1591trl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591trl.values = true := by
  decide +kernel
theorem c1591trr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591trr.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1591trl c1591trr (by decide +kernel) c1591trl_closed c1591trr_closed
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 5934701207
noncomputable def c1592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc70310003c0000c4c31
noncomputable def c1592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c1592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1592tll c1592tlr
noncomputable def c1592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfffe00cfcfe30cbc3233f8ffe
noncomputable def c1592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cfcf3f0cfc03fc0f033fccf
noncomputable def c1592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1592trl c1592trr
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1592t⟩
theorem c1592tll_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tll.values = true := by
  decide +kernel
theorem c1592tlr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tlr.values = true := by
  decide +kernel
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1592tll c1592tlr (by decide +kernel) c1592tll_closed c1592tlr_closed
theorem c1592trl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592trl.values = true := by
  decide +kernel
theorem c1592trr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592trr.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1592trl c1592trr (by decide +kernel) c1592trl_closed c1592trr_closed
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 5998701207
noncomputable def c1593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70310003c0000c43f1
noncomputable def c1593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c1593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1593tll c1593tlr
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cfcf3f0cff03c0cff33c00f00cf0333ff8c3233fbcfefffb00f
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1593t⟩
theorem c1593tll_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tll.values = true := by
  decide +kernel
theorem c1593tlr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tlr.values = true := by
  decide +kernel
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1593tll c1593tlr (by decide +kernel) c1593tll_closed c1593tlr_closed
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 6190701207
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3d003f403f10c0f4333d3cf00ffc000000f0003c3000031
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3fc3f3f3fccf00ff00cfc0f30c0c830fe0f3fbccf3
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 7726701227
noncomputable def c1595tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300cc3033c0c3c333c00033c000003000c30300c
noncomputable def c1595tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f310fc4c31f0c4f31ff30031f3303cccf33031
noncomputable def c1595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1595tll c1595tlr
noncomputable def c1595trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf0f40fd3fc7ff130f70fd
noncomputable def c1595trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cffefffbc0fffc8cfe30cbc32f3cbcfe
noncomputable def c1595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1595trl c1595trr
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1595t⟩
theorem c1595tll_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tll.values = true := by
  decide +kernel
theorem c1595tlr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tlr.values = true := by
  decide +kernel
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1595tll c1595tlr (by decide +kernel) c1595tll_closed c1595tlr_closed
theorem c1595trl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595trl.values = true := by
  decide +kernel
theorem c1595trr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595trr.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1595trl c1595trr (by decide +kernel) c1595trl_closed c1595trr_closed
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 7726701247
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f13cfc403f1300c7c0310cfc4f00cfc030300c00000f000cc0300031
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03ff00f0c3f8f0fefc3fbc0fd0c0c800fd0c0f7303d303f73032
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 7726701327
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef03cc3d03f4c3230300310003c0000303f1
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 7726701387
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03c0fd30c8cfe00c43f10003c003030c3d
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 7726701427
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0fd30c8cfe00c43f10003c0030f0c3d
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 7726701447
noncomputable def c1600tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8a040002d2b2812ceb15ba6d2b3aa56e9b4000b15ba6d2b3ac56e9b4000a95ba6d0b3a804e9b4acea013a6d27538000100000000004000538000100000a013a6d0b3aa56e9b4
noncomputable def c1600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27598a2bab9000ab4ad336759ad2bab99d66000aae4059ad2bab9016628aeae4b3a800289dacea000a2740000051595000095a56540004569595000a000a2740598002ab9
noncomputable def c1600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10662529) c1600tll c1600tlr
noncomputable def c1600trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xacea0000e28002a5696ae000a0000e2805980515d59d660145754b3a800038a016715a5754059a5695d59d6695a5754b3a8a2b4cdaceab4ad3340028a2b4cdacea28ad336759c5695d5
noncomputable def c1600trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5680027479d5a0009d1c0568a2b727015ab4adc9e756ad2b7279d5a28adc9c00280516ae2cea0145ab8b3ac5696aeacea95a5ab8002c5696aeaceb15a5abab3a80516ae
noncomputable def c1600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771656947374) c1600trl c1600trr
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771665081549) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x144515ad2b8ad295a40010000), (unpackWindows 6 3 5 0x2b3a96759d6602cc0028000), c1600t⟩
theorem c1600tll_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tll.values = true := by
  decide +kernel
theorem c1600tlr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tlr.values = true := by
  decide +kernel
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10662529) c1600tll c1600tlr (by decide +kernel) c1600tll_closed c1600tlr_closed
theorem c1600trl_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600trl.values = true := by
  decide +kernel
theorem c1600trr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600trr.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771656947374) c1600trl c1600trr (by decide +kernel) c1600trl_closed c1600trr_closed
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771665081549) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 7726701467
noncomputable def c1601tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x2df2f01ab2bc47df2f01ab2bc42df2f00052bc47df2f00052bc40000501ab2bc4016f900000308cbef9000003080000000000100000a900000100be5e9000001000000500052bc4
noncomputable def c1601tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x16f95d56b7d4cbef95d56b7d4cbef9000067d4016f93556b7d4cbef93556b7d42df2faaeb2bc47df2faaeb2bc42df2f5aeb2bc47df2f5aeb2bc400005aaeb2bc4016f9000067d4
noncomputable def c1601tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23000198084) c1601tlll c1601tllr
noncomputable def c1601tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x500002aa52df2f00002aa5000005aeab69500000aaeab6950000000055695000005d56d2810000000aad281cbef900aab7d40000000002281000003556d2810000001aab695
noncomputable def c1601tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2df2f000d55dd016f9000555bdcbef9000555bd00005000d55ddcbef95aeab5bd016f9aaeab5bd016f901aab5bdcbef901aab5bd016f95aeab5bdcbef9aaeab5bd
noncomputable def c1601tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2215717793442469) c1601tlrl c1601tlrr
noncomputable def c1601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25258713855956) c1601tll c1601tlr
noncomputable def c1601trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xbe5f73556bae5000b75d56bae5000b700006ae5be5f700006ae5000b73556bae500005155755dd2df2f155755dd00005aad755dd2df2faad755dd7df2faad755dd7df2f155755dd
noncomputable def c1601trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2df2faaeab8ae7df2f01aab8ae2df2f5aeab8ae7df2f5aeab8ae2df2f0000049a7df2f0000049a000b700aabae5be5f700aabae5000050000048a2df2f01aab8ae
noncomputable def c1601trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3349075329465061) c1601trll c1601trlr
noncomputable def c1601trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xbe5f7000d5cca000b7aad75cca000b700002ccabe5f700002cca000b7000d5cca000055aeab8b600005aaeab8b62df2f000558ae7df2f000558ae0000501aab8b600005000558b6
noncomputable def c1601trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xbe5f100002957000b11557592fbe5f11557592f000b100002957be5f1000d592f000b1aad7592f000b715575ccabe5f715575cca000b1000d592fbe5f1aad7592f
noncomputable def c1601trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3349076629740746) c1601trrl c1601trrr
noncomputable def c1601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2215720660940974) c1601trl c1601trr
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2215717794305501) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 5 0x15575aad75000d500055aaeab5aeab01aab00aab5d56b3556b000060000200000), (unpackWindows 8 4 5 0xcbef9016f9be5f7000b77df2f2df2f0000500000), c1601t⟩
theorem c1601tlll_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601tlll.values = true := by
  decide +kernel
theorem c1601tllr_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601tllr.values = true := by
  decide +kernel
theorem c1601tll_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23000198084) c1601tlll c1601tllr (by decide +kernel) c1601tlll_closed c1601tllr_closed
theorem c1601tlrl_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601tlrl.values = true := by
  decide +kernel
theorem c1601tlrr_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601tlrr.values = true := by
  decide +kernel
theorem c1601tlr_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2215717793442469) c1601tlrl c1601tlrr (by decide +kernel) c1601tlrl_closed c1601tlrr_closed
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25258713855956) c1601tll c1601tlr (by decide +kernel) c1601tll_closed c1601tlr_closed
theorem c1601trll_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601trll.values = true := by
  decide +kernel
theorem c1601trlr_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601trlr.values = true := by
  decide +kernel
theorem c1601trl_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3349075329465061) c1601trll c1601trlr (by decide +kernel) c1601trll_closed c1601trlr_closed
theorem c1601trrl_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601trrl.values = true := by
  decide +kernel
theorem c1601trrr_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601trrr.values = true := by
  decide +kernel
theorem c1601trr_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3349076629740746) c1601trrl c1601trrr (by decide +kernel) c1601trrl_closed c1601trrr_closed
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2215720660940974) c1601trl c1601trr (by decide +kernel) c1601trl_closed c1601trr_closed
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 3) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2215717794305501) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 7726701527
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cff00c3cf300000f003f000f00f3c
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3ff8ff233fbc0f3cc80fd30c8c3d0cc43f13cf4cf2
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 7726701547
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0fd30c8cfe00c43f10003c0030f0c3d
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 7726701567
noncomputable def c1604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f03f8c3203c8cfe30f40310fc403c0003c0030f00fd
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1604t⟩
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  decide +kernel
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 7726701587
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4c3c00c7f000003c000c03cc0
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0ffc3cf323cf40fd30c8cfe
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 9006701207
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03f4c3233f83f10003c0000c4c3d
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 10414701207
noncomputable def c1607tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70310003c0000c4cf1
noncomputable def c1607tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdc0f4c3df0f70fd
noncomputable def c1607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1607tll c1607tlr
noncomputable def c1607trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcf8c3e3ff7ffd30cbc3e
noncomputable def c1607trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33fcc33ffbffef00ffc3
noncomputable def c1607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1607trl c1607trr
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1607t⟩
theorem c1607tll_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tll.values = true := by
  decide +kernel
theorem c1607tlr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tlr.values = true := by
  decide +kernel
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1607tll c1607tlr (by decide +kernel) c1607tll_closed c1607tlr_closed
theorem c1607trl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607trl.values = true := by
  decide +kernel
theorem c1607trr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607trr.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1607trl c1607trr (by decide +kernel) c1607trl_closed c1607trr_closed
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 10478701207
noncomputable def c1608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c7c000000c0000c70f1
noncomputable def c1608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff70320ff73fd3ff70fd33f7c3dc0f4c3d03f7cfd
noncomputable def c1608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1608tll c1608tlr
noncomputable def c1608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe3ff8cfefcfb0fef3f833eccf8c3e00fb03ef0f8f3e
noncomputable def c1608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33cfc3ff0ccc3300fc03f30cc0f
noncomputable def c1608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1608trl c1608trr
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1608t⟩
theorem c1608tll_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tll.values = true := by
  decide +kernel
theorem c1608tlr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tlr.values = true := by
  decide +kernel
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1608tll c1608tlr (by decide +kernel) c1608tll_closed c1608tlr_closed
theorem c1608trl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trl.values = true := by
  decide +kernel
theorem c1608trr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trr.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1608trl c1608trr (by decide +kernel) c1608trl_closed c1608trr_closed
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 11054701207
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd03f4cfd0ff43f130f40310003c00f0c7c3d
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fff3f0cfcf3f03ff3e33fbc3ef0c8c3e3cf8ffe
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 11118701207
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc323ff7cfd0ff7ffd03f4c3df0f40310003c000fc4cfd
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fff3f0cfcf3f03fcfe3ffbf3ef0f8f3e33fbffe
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 11630701207
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33f8003003cc3d03f40310003c000fc4c32
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 11694701207
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33f8003003cc3d03f40310003c000fc4c32
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 11758701207
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f4303dfc3c403f1000f40031003c730000000030003c000f0f1
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03cf00f3c00ff0030003ff03e0c3f83032000cbc0320c0f80003
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 11950701207
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33f8003003cc3d03f40310003c000fc4c32
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 12014701207
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33f8003003cc3d03f40310003c000fc4c32
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 12270701207
noncomputable def c1616tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c0ff303fc003cc03f300fc0003c000000030003c000fc00
noncomputable def c1616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd0c3f43c3d3f0f4f33d000f4303d003c403f103fc4f03d
noncomputable def c1616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1616tll c1616tlr
noncomputable def c1616trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0333f0cc3cfe0cff800330c0f83c3e00ff430320f0c830fe
noncomputable def c1616trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f33c330f3cc3cf0cf0303c3c0f0003c300f3c03cfc0f
noncomputable def c1616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1616trl c1616trr
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1616t⟩
theorem c1616tll_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tll.values = true := by
  decide +kernel
theorem c1616tlr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tlr.values = true := by
  decide +kernel
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1616tll c1616tlr (by decide +kernel) c1616tll_closed c1616tlr_closed
theorem c1616trl_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616trl.values = true := by
  decide +kernel
theorem c1616trr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616trr.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1616trl c1616trr (by decide +kernel) c1616trl_closed c1616trr_closed
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 12334701207
noncomputable def c1617tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc7f300fc303fcc03f003fc0000000f000fc000f300
noncomputable def c1617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f4fc3d3ccf400fd0c0f4f03d0f0c403f103fc43c3d
noncomputable def c1617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c1617tll c1617tlr
noncomputable def c1617trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30fe0f3f833fe0f0c8fc3200ff430323c0c8f332
noncomputable def c1617trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccf0cc3cf30f3c33c3c0f0c03cf00f0303cfc0f
noncomputable def c1617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1617trl c1617trr
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1617t⟩
theorem c1617tll_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tll.values = true := by
  decide +kernel
theorem c1617tlr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tlr.values = true := by
  decide +kernel
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c1617tll c1617tlr (by decide +kernel) c1617tll_closed c1617tlr_closed
theorem c1617trl_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617trl.values = true := by
  decide +kernel
theorem c1617trr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617trr.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1617trl c1617trr (by decide +kernel) c1617trl_closed c1617trr_closed
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 12398701207
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33f8033003cc3d03f40310003c000fc4c32
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 14126701227
noncomputable def c1619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf0300ccc33000c0003000f00300c
noncomputable def c1619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f0c43f1cfc7031cf33fcc00c4c31
noncomputable def c1619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1619tll c1619tlr
noncomputable def c1619trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd30f7c3d03f4cfd
noncomputable def c1619trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3ffcfe30cbc3233f8ffe
noncomputable def c1619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1619trl c1619trr
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1619t⟩
theorem c1619tll_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tll.values = true := by
  decide +kernel
theorem c1619tlr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tlr.values = true := by
  decide +kernel
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1619tll c1619tlr (by decide +kernel) c1619tll_closed c1619tlr_closed
theorem c1619trl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619trl.values = true := by
  decide +kernel
theorem c1619trr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619trr.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1619trl c1619trr (by decide +kernel) c1619trl_closed c1619trr_closed
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 14126701247
noncomputable def c1620tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2dc4a040007fb12812df3fec65f1f7cffb197c00000008a05f7c80004082df200225f00568000100000000004024b380001002df20001021f7c800897c
noncomputable def c1620tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbe648ff6b16f9947fdac57df28ff62f4b7cc7fd8bd7df31ff62f6f99005b8ad000a000b6d73258002d9d00008ff625400047fd895be640001684b7ca3fd8bd
noncomputable def c1620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 374933) c1620tll c1620tlr
noncomputable def c1620trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcbeffec7f973258000382016e0023f972fb8008fe5016ffec7f96f97811fedd000bd8ffb75f7cffb57c97df22dc5f24b7cffb57c9000a047fb76f97f63fedd
noncomputable def c1620trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16fd8ff3df2fbf63fcf7cbee000b3bc05b811fcf7cbee047f3def97a3fdbd6be5f1ff6f58002a3fdbc6000a016ef1af97805bbc6000b1ff6f1805b8002cef
noncomputable def c1620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090314) c1620trl c1620trr
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789346457545) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x763f023f1ff51fe805bff6200200010000), (unpackWindows 9 3 5 0x3ef92df397dc05bdf32be5f992c0028000), c1620t⟩
theorem c1620tll_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tll.values = true := by
  decide +kernel
theorem c1620tlr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tlr.values = true := by
  decide +kernel
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 374933) c1620tll c1620tlr (by decide +kernel) c1620tll_closed c1620tlr_closed
theorem c1620trl_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620trl.values = true := by
  decide +kernel
theorem c1620trr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620trr.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090314) c1620trl c1620trr (by decide +kernel) c1620trl_closed c1620trr_closed
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789346457545) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 14126701327
noncomputable def c1621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f43f130f7fccfc33ccc00c7c0c0030c0cf300000f003f00ff00f0c
noncomputable def c1621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3ff8f3233fbc3ffff43fd3ff4cfdfcf40fdf3f4c32
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1621t⟩
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tl.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tr.values = true := by
  decide +kernel
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 14126701347
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3d0fc7fcc00c4c3dfc33fc0f033f000003c00f303ccc
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccfe3ffbf3f30c8ffdfff7cfd03f4cfd0ff4f32
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 14126701387
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3df0f4f3d0fc7fcc00c4c3dfc33fc0f033f000003c00f303ccc
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fcffe30fcf3f3ccbffd30c83fd33f7cfd3ff4cfe
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 14126701427
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcffef0ffcfffff4c32f3f43fd3ff4cfe
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 14126701447
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f7c310fc4c3df3f3ffc0003c00f0f0031
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccfe3ffbc3ffff4c32f3f43fd3ff7c32
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 14126701467
noncomputable def c1626tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x228100002ab4a04b19e6eb7e42c662aadf91f198aab7e47c679badf91f1980003082c660019f926f480001000000000040005480001002c660000c21f1980067e4
noncomputable def c1626tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c66bcdd6f400280d9bc52c666cdd6f5f199b375bd2c66bcdd6f63378002aa52c6601556f40002f3769500000155a540001b37695000a000aa95f1980555bd
noncomputable def c1626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107926145) c1626tll c1626tlr
noncomputable def c1626trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2337800049a8cde01562ba6f8e6ebccd9be22aaf334058e6ebccd000a00012280588006ccd9be2001b334002dd79bc5000b55e6f16337d579bc58cdf75e6f140588aabccd
noncomputable def c1626trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16375e677e6f8dd799df9be2036677c058d5799df9be355e677c05880029d79be2000a75c0029b378b68cdebcde2b800280558b6000abcde2d805880d99df
noncomputable def c1626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420108392622) c1626trl c1626trr
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420080745413) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x175e6abc80d95e6e6cdc02ae6eb155600180010000), (unpackWindows 7 3 5 0xf8ccb19cdf1016319bc0028000), c1626t⟩
theorem c1626tll_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tll.values = true := by
  decide +kernel
theorem c1626tlr_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tlr.values = true := by
  decide +kernel
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107926145) c1626tll c1626tlr (by decide +kernel) c1626tll_closed c1626tlr_closed
theorem c1626trl_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626trl.values = true := by
  decide +kernel
theorem c1626trr_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626trr.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420108392622) c1626trl c1626trr (by decide +kernel) c1626trl_closed c1626trr_closed
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420080745413) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 14126701527
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d0cc7ffc00c43f10ff0cfcf3f03c00003c00f0f0ffc
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe3fc8cfef0ffffd30c83fd33f7cfd3ff4cf2
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 14126701547
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcffef0ffcfffff4c32f3f43fd3ff4cfe
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 14126701567
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f30c8cfe0ff4ffdfff7cfe
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 14126701587
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30c8cfe0ff4ffdfff4ffe
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 15406701207
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf0c43f10003c0000c4c3d
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ffbc3ff3ffc323ff7ffd30c8cfe
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 16686701207
noncomputable def c1632tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0009e74000004f4950000f9c5254000467149500000008a0400009e92810000000040005380001005b4e00004000004e29281
noncomputable def c1632tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156f9c66d5ab6ce338ad0156013e6d56d5804f9b56ada27ce2b4002ce338ad6ada0009e7400289f38ad2ada27ce2b4ab6ce338ad
noncomputable def c1632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736184248221) c1632tll c1632tlr
noncomputable def c1632trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ada013d738002be715a6000b19c5698ab6804f5ce2ada0000e29ab6800038a015719c66d56d5c6719b5000a0000e28002804f5a6
noncomputable def c1632trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d5ce336c7015627cdb1d6d589f36c7015738cdb1c05580026bf6adaf9c5738ab6c6715ce6adb19c57396d580026bf
noncomputable def c1632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736249714126) c1632trl c1632trr
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569204935093) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x138cc4f9c6717ce2013c0010000), (unpackWindows 6 3 5 0x1ab6956d5b5602ac0028000), c1632t⟩
theorem c1632tll_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tll.values = true := by
  decide +kernel
theorem c1632tlr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tlr.values = true := by
  decide +kernel
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736184248221) c1632tll c1632tlr (by decide +kernel) c1632tll_closed c1632tlr_closed
theorem c1632trl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632trl.values = true := by
  decide +kernel
theorem c1632trr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632trr.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736249714126) c1632trl c1632trr (by decide +kernel) c1632trl_closed c1632trr_closed
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569204935093) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
