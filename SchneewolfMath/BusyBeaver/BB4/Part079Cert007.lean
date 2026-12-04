import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c549M : Machine 4 := unpackMachine4 4911047347
noncomputable def c549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031c0c43cc00000ccc3333cc
noncomputable def c549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb0f233cb3323cc7f31c0c80f2
noncomputable def c549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c549tll c549tlr
noncomputable def c549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfcfecffb0fec0fb33e03f8cfe
noncomputable def c549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3ff0f333fc0f33ccff3303cf0f
noncomputable def c549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c549trl c549trr
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549tll_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tll.values = true := by
  decide +kernel
theorem c549tlr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tlr.values = true := by
  decide +kernel
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c549tll c549tlr (by decide +kernel) c549tll_closed c549tlr_closed
theorem c549trl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trl.values = true := by
  decide +kernel
theorem c549trr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trr.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c549trl c549trr (by decide +kernel) c549trl_closed c549trr_closed
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 4920647347
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c80ff10ffc4c0320ccc403f100000c0cc000c433f1
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f30330c03c33cf30ff80ffe303f80cfe333f8cffe
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 2) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 4923847347
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73310f333cc00000ccc330031
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c8cf2c0cb33203cbcf2
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c551tll c551tlr
noncomputable def c551trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfeccf80fec3f83fe
noncomputable def c551trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f33ccff3303ff0f
noncomputable def c551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c551trl c551trr
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551trl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trl.values = true := by
  decide +kernel
theorem c551trr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trr.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c551trl c551trr (by decide +kernel) c551trl_closed c551trr_closed
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 4927047347
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc43f31000c43331cccc4c3cc03f30c0cc000000fc000f30cfcc
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3e303f8cff2300f8c33e033c8ccf2300c800f2303c8c3f2
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfcc3cf3cf3cc03f3cc0cc30f3333f8c3fe33ffb30f3
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cfcff3f3f0fcc33f3ccf0cc3f330fcffcc300fcc03c3f0f
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 4879047367
noncomputable def c553tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17725ada4801dc96b692012725ada48d49c96b6920077000982c00000000401cbd000981cd634002607000025ada48
noncomputable def c553tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x358d35ad85c72f496b617358d25ad85c72f4d6b617017735ada4801dcd6b692012735ada48d49cd6b692357735ada48
noncomputable def c553tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3674115594824) c553tllll c553tlllr
noncomputable def c553tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ee5b5ad87cc6b004b61f0ee5b5ad87c9396d6b61f2ee5812d87c000e04b61f0ee5812d87c939604b61f17ac012d87c
noncomputable def c553tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17abb5b4eb95ea4d6d3ae71a935b4eb9002ed6d3ae4003b5b4eb9c6b0d6b61f000000022810000d6d0a0400935b4eb9
noncomputable def c553tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1626775148668) c553tllrl c553tllrr
noncomputable def c553tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3679981705824) c553tlll c553tllr
noncomputable def c553tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x369d91e0000da14e08077000058a000096c247b58d00003825eb004d3ba71ac0134ee972f40000e080000045382
noncomputable def c553tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17735b092e01dcd6c24b812735b092ed49cd6c24b817725b092e01dc96c24b812725b092ed49c96c24bb57725b092e
noncomputable def c553tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3679981669414) c553tlrll c553tlrlr
noncomputable def c553tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38130fbad63496b70d9cbd35adc36d634d6b70db58d012dc3672f400270db58d0009c3672f404b70d9cbd25adc36
noncomputable def c553tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7735ad5d2d49c96b574817725ad5d2d5dc96b574807725ad5d272f4da76f2b58d369dbcad5dc002574812725ad5d2
noncomputable def c553tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57269194) c553tlrrl c553tlrrr
noncomputable def c553tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3674132384046) c553tlrl c553tlrr
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3413347356345) c553tll c553tlr
noncomputable def c553trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cbd35b0be2d634da76579cbd25b0be2d63496c2f88000369d95ed49cd6b574817735ad5d2d5dcd6b5749cbd369d95e
noncomputable def c553trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24e5b5b0fea5eb004c3fab1ac0130fea3b96d6c3faa4e58130fea72f49a76f8b58d269dbe23b9604c3faaee58130fea
noncomputable def c553trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3680037964770) c553trlll c553trllr
noncomputable def c553trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ee58000d27c6b0000120c0038002717000ed6d1c5f1a380004835eb0d6c3fab1ac35b0fea5e8e000120cee58000483
noncomputable def c553trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee5a5add37bb9604b74dd7ac012dd37c6b004b74dcee5812dd37c6b0000349d7ac0009d37c6b000274de4e5812dd37
noncomputable def c553trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1626718866727) c553trlrl c553trlrr
noncomputable def c553trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222758166506) c553trll c553trlr
noncomputable def c553trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7f80096c3bb96d6b74dd7ac35add37c6b0d6b74dcee5b5add37bb9696b74dd7ac25add37c6b096b74de4e5b5add37
noncomputable def c553trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24e925ad6c35eae04b5b0f1ab812d6c33ba496b5b0e4e9012d6c3d63e0025b0c009012d6c33ba404b5b0eee9012d6c3
noncomputable def c553trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1975550777027) c553trrll c553trrlr
noncomputable def c553trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31abb5ad6c393a4d6b5b0eee935ad6c35eaed6b5b0f58fa5ad6c35eae96b5b0f1aba5ad6c372fe96b5b0cee935ad6c3
noncomputable def c553trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31abb5b4777c6a4d6d1ddc00bb5b47775eaed6d1ddc00935b4777d63ed6b5b0d7ab8134777c6ae04d1ddd7a935b4777
noncomputable def c553trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1975607023299) c553trrrl c553trrrr
noncomputable def c553trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3223680898755) c553trrl c553trrr
noncomputable def c553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2535546608951) c553trl c553trr
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79244744146) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6b6804d1ad6a5ad025a00240010000), (unpackWindows 20 3 5 0xd634e5eb1ac2f58c6aebd5c00be3525ea4004b57702eed49c09380775dcb9396772c0038000), c553t⟩
theorem c553tllll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tllll.values = true := by
  decide +kernel
theorem c553tlllr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlllr.values = true := by
  decide +kernel
theorem c553tlll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3674115594824) c553tllll c553tlllr (by decide +kernel) c553tllll_closed c553tlllr_closed
theorem c553tllrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tllrl.values = true := by
  decide +kernel
theorem c553tllrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tllrr.values = true := by
  decide +kernel
theorem c553tllr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1626775148668) c553tllrl c553tllrr (by decide +kernel) c553tllrl_closed c553tllrr_closed
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3679981705824) c553tlll c553tllr (by decide +kernel) c553tlll_closed c553tllr_closed
theorem c553tlrll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrll.values = true := by
  decide +kernel
theorem c553tlrlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrlr.values = true := by
  decide +kernel
theorem c553tlrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3679981669414) c553tlrll c553tlrlr (by decide +kernel) c553tlrll_closed c553tlrlr_closed
theorem c553tlrrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrrl.values = true := by
  decide +kernel
theorem c553tlrrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrrr.values = true := by
  decide +kernel
theorem c553tlrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57269194) c553tlrrl c553tlrrr (by decide +kernel) c553tlrrl_closed c553tlrrr_closed
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3674132384046) c553tlrl c553tlrr (by decide +kernel) c553tlrl_closed c553tlrr_closed
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3413347356345) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553trlll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trlll.values = true := by
  decide +kernel
theorem c553trllr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trllr.values = true := by
  decide +kernel
theorem c553trll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3680037964770) c553trlll c553trllr (by decide +kernel) c553trlll_closed c553trllr_closed
theorem c553trlrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trlrl.values = true := by
  decide +kernel
theorem c553trlrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trlrr.values = true := by
  decide +kernel
theorem c553trlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1626718866727) c553trlrl c553trlrr (by decide +kernel) c553trlrl_closed c553trlrr_closed
theorem c553trl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222758166506) c553trll c553trlr (by decide +kernel) c553trll_closed c553trlr_closed
theorem c553trrll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrll.values = true := by
  decide +kernel
theorem c553trrlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrlr.values = true := by
  decide +kernel
theorem c553trrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1975550777027) c553trrll c553trrlr (by decide +kernel) c553trrll_closed c553trrlr_closed
theorem c553trrrl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrrl.values = true := by
  decide +kernel
theorem c553trrrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrrr.values = true := by
  decide +kernel
theorem c553trrr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1975607023299) c553trrrl c553trrrr (by decide +kernel) c553trrrl_closed c553trrrr_closed
theorem c553trr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3223680898755) c553trrl c553trrr (by decide +kernel) c553trrl_closed c553trrr_closed
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2535546608951) c553trl c553trr (by decide +kernel) c553trl_closed c553trr_closed
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79244744146) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 4885447367
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf320fcc8cc32000c4c0320ccc833cc33f30c0cc000000c00333303fcc
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f3cfcf3ff33ffccf0f33f3cf3c3303c3b3033cfccf33f3
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 4888647367
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf320fcc8cc32030c4c0320ccc8cfcc0ff30cccc00000c0cc0cf300031
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f3cfcf3ff33ffccf0f33f3cf3c3303c3b3033cfccf33f3
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 4895047367
noncomputable def c556tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3333003cc30f30c0cc0000000c0003300ccc
noncomputable def c556tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c80331300cb3fcc03f30cfcc0ff300031
noncomputable def c556tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c556tlll c556tllr
noncomputable def c556tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f20fccb3f32003c80f3230cc83332cccc8cf32
noncomputable def c556tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c38c30e03c38c00e333c8c3f233fc8cc0e
noncomputable def c556tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c556tlrl c556tlrr
noncomputable def c556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c556tll c556tlr
noncomputable def c556trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c33cf0cc303333338c3ce33f3b3033
noncomputable def c556trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3cc3cf3cf3cf30f30fccf3f330c3ccf0f3
noncomputable def c556trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c556trll c556trlr
noncomputable def c556trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c300fcc03f3ff3ccfccf3f30ffccfff3
noncomputable def c556trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0f0cc3f330f0fc3f30cf
noncomputable def c556trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211983) c556trrl c556trrr
noncomputable def c556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c556trl c556trr
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c556t⟩
theorem c556tlll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlll.values = true := by
  decide +kernel
theorem c556tllr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tllr.values = true := by
  decide +kernel
theorem c556tll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c556tlll c556tllr (by decide +kernel) c556tlll_closed c556tllr_closed
theorem c556tlrl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlrl.values = true := by
  decide +kernel
theorem c556tlrr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlrr.values = true := by
  decide +kernel
theorem c556tlr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c556tlrl c556tlrr (by decide +kernel) c556tlrl_closed c556tlrr_closed
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c556tll c556tlr (by decide +kernel) c556tll_closed c556tlr_closed
theorem c556trll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trll.values = true := by
  decide +kernel
theorem c556trlr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trlr.values = true := by
  decide +kernel
theorem c556trl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c556trll c556trlr (by decide +kernel) c556trll_closed c556trlr_closed
theorem c556trrl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trrl.values = true := by
  decide +kernel
theorem c556trrr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trrr.values = true := by
  decide +kernel
theorem c556trr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211983) c556trrl c556trrr (by decide +kernel) c556trrl_closed c556trrr_closed
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c556trl c556trr (by decide +kernel) c556trl_closed c556trr_closed
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 4920647367
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300f803f203fc833320ffc4c032003c833f1033c43cf1000c400003033033cc0c3c40ff1
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0f33c33cf0c03cf0f33f3cc30cf33ff8c3fe03ff8ccfe33cf8c0fe00ffb3033
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 4927047367
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff30003103f30cfcc0ff30c3cc0cf30c0cc0000003c000f3333cc
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f80f3e033c8c3f233fc83f32cfccb3332300c8333203cc800f2
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3ccfcf33c3cc0cf30f3cf30330c3ccc3fe303f8ccfe33ffb30f3
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cfcff3c3f0fcc33f3ccfcffccfff3ccfccf3f30ffcc300f
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 4866247387
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c80331300c800f203330cccc000000cc0303300031
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3c3333333cb303300ccf3333
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 4866295427
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f0c03ccc0f0f000000003000cc000003c
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c00f2cc0cf300d00034c00d0c034c032
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 4866319427
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0313037c0d03f30fc0003c0030f0031
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303fcf203cb0f233c8c33
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 4866375427
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c33303f0f2f0f703203c8cf2
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 4866295527
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8cffc000c40f0d0ff00c0fc000000c000cf00ccfc
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccfcf3ff30c03f3c3333cc800f2cc0cf3f33
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 4866303527
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c80031030c40f0d303f0ccfc0000033c00ff00cffc
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccfcf3ff30c03f3c3333cc800f2cc0cf3f33
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 4866335527
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc0cc00310000033c0303f00f3d
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 4869447547
noncomputable def c566tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cff0031c0c70fc000003c03f03fc
noncomputable def c566tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3cbff10fc73f13fc7032
noncomputable def c566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c566tll c566tlr
noncomputable def c566trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3b0ce0f3bff20fcb3f23fcb00e
noncomputable def c566trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0fff38c33303cccf
noncomputable def c566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c566trl c566trr
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566tll_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tll.values = true := by
  decide +kernel
theorem c566tlr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tlr.values = true := by
  decide +kernel
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c566tll c566tlr (by decide +kernel) c566tll_closed c566tlr_closed
theorem c566trl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566trl.values = true := by
  decide +kernel
theorem c566trr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566trr.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c566trl c566trr (by decide +kernel) c566trl_closed c566trr_closed
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 4875847547
noncomputable def c567tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc403100000fcc3f3031
noncomputable def c567tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f200cb03203c8cf2
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c567tll c567tlr
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f30ccc0f333cfce0f3b3ce033bff2003b00ec33bfce
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c567t⟩
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tll.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tlr.values = true := by
  decide +kernel
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 4879047547
noncomputable def c568tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4f31fcc433100c7031ccc43fc03f30fc0f0000003030c0cf033fc
noncomputable def c568tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03bff2003b3f2f3c83f23fcb0f2ccc80f2c0c8ff1ffc40320cc8cf2
noncomputable def c568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c568tll c568tlr
noncomputable def c568trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0f333cc33300ccc333cccfce0f3b3ce333b30e033b0cef33bfce
noncomputable def c568trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3ff0fcc3cf0ff03c00fc03cc0f0c3c0cf
noncomputable def c568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c568trl c568trr
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tll_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tll.values = true := by
  decide +kernel
theorem c568tlr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tlr.values = true := by
  decide +kernel
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c568tll c568tlr (by decide +kernel) c568tll_closed c568tlr_closed
theorem c568trl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trl.values = true := by
  decide +kernel
theorem c568trr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trr.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c568trl c568trr (by decide +kernel) c568trl_closed c568trr_closed
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 4885447547
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c80c310cfc43ff1333f0cffc000000f00303f00031
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f33f3cffcc300fcc0cf3c3333cc800f203f3b3f33
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 4888647547
noncomputable def c570tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f31cccc40f3100cc43c31cf0c433310c0c4cffc000c4ccfc00000c0fc30ff33031
noncomputable def c570tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc8cff2033c800f2303c8ccf230cc8c032330c83ff10cfc733f1cffc4cf32
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c570tll c570tlr
noncomputable def c570trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3ccccf3f33cc0cc0fce33f3b3c3333338c0ce03338cf0e33038c30e00338c3ce
noncomputable def c570trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcfcc33c3f0fcfc3f3ccf0cc3c3c0fcf03c300fccfcf3ff3cc03f330f
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c570t⟩
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tll.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlr.values = true := by
  decide +kernel
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trl.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trr.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 4895047547
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff1ccfc43ff100fc4003100cc433f130ff00cfc333f000fc000000cc0303f0cffc
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ce30c38cf0e300380ff233fc8cc0e333c8c0f2033c8cf32330c8c332003c8c3f2
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f3cc3cf3cf30fccf333303ccf3f33cf0cf30330f0cccfce30f380fce0c0cc3333
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3f3fcf0cf3f30cfcf33f33cf0fc3c330fccc3c3c0f0c03f300fcf03f3f0f
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 4911047547
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf203cbff1c0cb0f2cfc70310fc70fc00000fc00c4ff1
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecffb03e3fcbff2c3fbffe
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 4920647547
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c83ff1300c833f100000c0fc000c40ff1
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c300f0cf3ccffe303f8c3fe03ffb3033
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 4923847547
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf203cbff1c0cb0f2cfc70310fc70fc00000fc00c4ff1
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecffb03e3fcbff2c3fbffe
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 4927047547
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc4cffc000c40f3100ff0c3fc000000fc0303f00ffc
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff2033c8c3f203fc8c03203fc43ff1cffc400f2
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f30c3cf30f30cfcccffe303f8c3fe03ffb3033
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c3f0f0ffcf3ff30c03f30cf
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 4872647567
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf200c703100000fcc3f3032
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333f00ecfc8ff2ffc8c33
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 4879047567
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f31c0c73fc00c4331c3f33c003f30c000000c00f003fc
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3b00e3fc83f2cfcbff233c80f2c3c833200cb032cccbcf2
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f33cccc330ccc0f3cf3bcce0f3b0cecc380ce3338033
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cf3c3c30fcc3cc0f003f00ff03ff0f
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 4895047567
noncomputable def c578tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3f00cfc333f03cfc303f030fc000000cc0003f330fc
noncomputable def c578tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f230cc8cf32003c8c03233ff0003100cc4cc32
noncomputable def c578tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c578tlll c578tllr
noncomputable def c578tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e33fc83ff2cffc833f2333c803f230fcb33f2
noncomputable def c578tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccef3c38c0cef033bc30e3303bcc0e30c38cf0e
noncomputable def c578tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c578tlrl c578tlrr
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c578tll c578tlr
noncomputable def c578trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0cf30333c0cc3c3333f3bcfce00f38c3cef0f383033
noncomputable def c578trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3cfcccff33cc3cc0f330cccf33333cccc3f33
noncomputable def c578trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c578trll c578trlr
noncomputable def c578trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0f0cc3f330f0fc3c3c0fcffcc300fcc03f3c0f
noncomputable def c578trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcfccf3cf3cfcff3f3ccfcc33cf0cf0f33cfccf
noncomputable def c578trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12495) c578trrl c578trrr
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249038) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c578t⟩
theorem c578tlll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlll.values = true := by
  decide +kernel
theorem c578tllr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tllr.values = true := by
  decide +kernel
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c578tlll c578tllr (by decide +kernel) c578tlll_closed c578tllr_closed
theorem c578tlrl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlrl.values = true := by
  decide +kernel
theorem c578tlrr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlrr.values = true := by
  decide +kernel
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c578tlrl c578tlrr (by decide +kernel) c578tlrl_closed c578tlrr_closed
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trll.values = true := by
  decide +kernel
theorem c578trlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trlr.values = true := by
  decide +kernel
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c578trll c578trlr (by decide +kernel) c578trll_closed c578trlr_closed
theorem c578trrl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trrl.values = true := by
  decide +kernel
theorem c578trrr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trrr.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12495) c578trrl c578trrr (by decide +kernel) c578trrl_closed c578trrr_closed
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249038) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 4927047567
noncomputable def c579tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3103cc43ffc03ff0cffccfff0c3fc0cff0c0fc000000fc000ff333fc
noncomputable def c579tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f8c0fe0ffcb3ff2300fb33f203fc8c3f2003c80cf20cfc8cff2
noncomputable def c579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c579tll c579tlr
noncomputable def c579trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f303fcc33f3cc3ccf0f3ccfcfcffecc0cc0ffe30ffbc3fe33ff830f3
noncomputable def c579trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff3cffcfccf3cf3cf0ff3f30cf3c33c300fcffccfff30fc3c33cf
noncomputable def c579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c579trl c579trr
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 5 3 2 0xfcc3300), c579t⟩
theorem c579tll_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tll.values = true := by
  decide +kernel
theorem c579tlr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tlr.values = true := by
  decide +kernel
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c579tll c579tlr (by decide +kernel) c579tll_closed c579tlr_closed
theorem c579trl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579trl.values = true := by
  decide +kernel
theorem c579trr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579trr.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c579trl c579trr (by decide +kernel) c579trl_closed c579trr_closed
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 4875847587
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x31e31375665e4b80c4dd599790000000021404e2e02537563040b8094dd58c000004c90850178c7894dd58c000002539531c0074000094cb1e31e0002531c000000000080000009532420080c7800094c72031e25375630
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x741d5a350b9e6d07568d42e39439d5a350b8c78c00001e262e03000007899050e7568d42e0074000002c280000002147020000090851c09e31e000007021d02d37568e05b40b4dd5a38180c7800001c0801d095324b0a
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355740562072449) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x50e5137563a3874144dd58e8e79b4094dd2d68e50e25374b5a4143894dd2d6a06d025374b5a40b800009313a031e00024c4e38b8000093138e2e075665b3278c79d5996cca031e75665b3240b81d5996cc902e025394c4e
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x31e30025375ecb80c0094dd7b50e2c025381dcc79b4dd590672e06d3756419db40b0094e0771d02d3953809c0007000090170001d3242405c740b000009032e03002537a58c78700000903000013953240c00070094e543
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 479474274897550) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 570442346189870) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x2539494dd4dd5939530094e54c9000253242000080000), (unpackWindows 21 3 6 0x102e038b82031e78c78b81b31e6db4141d051439481b41e6d000741050e39438b80c31e31b40b1d02d438b0001c0000), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355740562072449) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 479474274897550) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 570442346189870) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 4879047587
noncomputable def c581tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93971ed3786ee5c7b4de100000008a0400045222813b971ed378407700098ac72f098f68c30cc000989c000000004000007629100000098f62730cc263da30
noncomputable def c581tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cbc769bbb2c331da6eec8077769b92e749dda6e4bb177769b92e00009114e08077000058a66191ed37870cc000038200000114e08077762958a
noncomputable def c581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1616593505761) c581tll c581tlr
noncomputable def c581trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17860000c276618000309c00047b1483000e0009c5c003c522717c5dc98f57499838000483c3300025919cbc263d646749c98f5748ee58000483
noncomputable def c581trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ee58131c775e1804c71dd78bc7b476f662f1ed1dbe4e58131c773ba51ed1dbe4e947b476f000e04c7aed7860131ee3661804c7b8eee947b476f
noncomputable def c581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023753788455) c581trl c581trr
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974611252806) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x263d8f691ec4098f629001314880010000), (unpackWindows 17 3 5 0x619872f0cc5d78bddd293a4774b1773a4e01dccc317865dcb9396772c0038000), c581t⟩
theorem c581tll_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tll.values = true := by
  decide +kernel
theorem c581tlr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tlr.values = true := by
  decide +kernel
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1616593505761) c581tll c581tlr (by decide +kernel) c581tll_closed c581tlr_closed
theorem c581trl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trl.values = true := by
  decide +kernel
theorem c581trr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trr.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023753788455) c581trl c581trr (by decide +kernel) c581trl_closed c581trr_closed
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974611252806) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
