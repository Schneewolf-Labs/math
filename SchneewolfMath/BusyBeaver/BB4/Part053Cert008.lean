import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c595M : Machine 4 := unpackMachine4 2304717247
noncomputable def c595tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a3eb5aec80a8f80ebb202a3e75aec800005a19714000000004000005a0710000010d344000028007b20
noncomputable def c595tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a3955da500a8e1d769402a38b5da500a8fd6d5b202a3f6aaec80a8f9ed5b202a3ebb56c80a8e00f6940
noncomputable def c595tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725804825376) c595tlll c595tllr
noncomputable def c595tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c7b4359400069a2281000003da05400000022812a387b425a0a8e2ed09682a395b425a000040e2281
noncomputable def c595tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15155da1f40541d7687d0150b5da1f40542ed2ff1001d5b435940545a12ff101507b4bfc405456d2ff1
noncomputable def c595tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1928138085) c595tlrl c595tlrr
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725407721792) c595tll c595tlr
noncomputable def c595trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a3e75d9128a8fd6d044a2a3e03d9128a8f9ed044a000a0001028002da0740a000b0d35028a8faed044a
noncomputable def c595trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xabb4328c0542ed0e1f01515b4387c0001ed03832a3f55d9128a8fdab644a01500000e0c0541ed0e1f
noncomputable def c595trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725762925642) c595trll c595trlr
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x47d15b5576d1f41ed55db47d0bb5576d1f4556b5db47d075ad76d1f42d6b5db47d16aad76d1f400075db47d155dab0d1f45ab6ac347d075dab0c0545a1ae3700016869aed1f400f6ac347d0b5dab0d1f400eb5db
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762121379) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22643697789) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x5a1ab56d55d96bb1d7601ed5b5576a9ed5ada0bb40f68434db55755ad6b59d6b01d7681c0038000), (unpackWindows 4 3 5 0x2a3e02a00028000), c595t⟩
theorem c595tlll_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tlll.values = true := by
  decide +kernel
theorem c595tllr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tllr.values = true := by
  decide +kernel
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725804825376) c595tlll c595tllr (by decide +kernel) c595tlll_closed c595tllr_closed
theorem c595tlrl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tlrl.values = true := by
  decide +kernel
theorem c595tlrr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tlrr.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1928138085) c595tlrl c595tlrr (by decide +kernel) c595tlrl_closed c595tlrr_closed
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725407721792) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trll_closed : every (GhostNGram.checkLocal c595M c595S 2) c595trll.values = true := by
  decide +kernel
theorem c595trlr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595trlr.values = true := by
  decide +kernel
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725762925642) c595trll c595trlr (by decide +kernel) c595trll_closed c595trlr_closed
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762121379) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22643697789) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 2304717447
noncomputable def c596tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a3955da500a8e1d769402a38b5da50000fd6d5b20003e7b56c8000faed5b202a3803da500a8fd56bb202a3e75aec80a8fad6bb20000a001ec8000000001000001681c4000005a197942a3e03aec80a8fdaabb20
noncomputable def c596tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15155da1f40541d7687d0150b5da1f40542ed2ff1001f5b435940541ed2ff101515b4bfc40079ed0d65000003da0540005a12fb100000008a040061ed09680018bb425a000656d096800010388a04007aed0d65
noncomputable def c596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725407721792) c596tll c596tlr
noncomputable def c596trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1515b4387c0541ed0e1f0150bb4387c0001ed03832a3f6ad9128054000038300015b40e0ca8fad7644a2a3e03d9128a8f9d7644a003ebb41128002800040a000b681d02800f9ed044a003f5b41128a8fd57644a
noncomputable def c596trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x11f456d55db47d07b5576d1f42ed55db47d155ad76d1f41d6b5db47d0b5ad76d1f45aab5db47d0001d76c1f45576ac307d16adab0c1f41d76ac3000168698fc1f400f6ac307d0b5dab0d1f400eb5db
noncomputable def c596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 720178339) c596trl c596trr
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95119485) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x16adaabb2d763aec03dab6aaed53dab5b417681ed0b55755ad6b59d6b01d7681c0038000), (unpackWindows 5 3 5 0x151f003e02a00028000), c596t⟩
theorem c596tll_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tll.values = true := by
  decide +kernel
theorem c596tlr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tlr.values = true := by
  decide +kernel
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725407721792) c596tll c596tlr (by decide +kernel) c596tll_closed c596tlr_closed
theorem c596trl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596trl.values = true := by
  decide +kernel
theorem c596trr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596trr.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 720178339) c596trl c596trr (by decide +kernel) c596trl_closed c596trr_closed
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95119485) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 2304717567
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x529c24d5944814a7002565120680e24d594481a07cd34d58a0681f24d3562814a7cd34d58a0680e009594481a07c024d58a000050002562814a7c024d58a000005926511400000000008000000592242000000164995860529f24d35628
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x680935649f4014a34d5927d00528d5947dc401a035651f390052895947dc4014a24d5927d00000025648540000489085010000126561404018e35649b6414a70d3565120018e25649b64000000002140401a025651f39
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 114410225243208) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x14a35649c27000009592240c014a25649c270001564992968529f34d58a521a07cd3562948014a0000090314a7c93562948529f00958a521a07c02562948000559224a0a0000126511808000500000a0a00019649b80e8681f24d58a52
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x680d59239bc00063564998300528d592719e07ca34d34d5b005289592719c01a025648e6f81f28934d356e07ca00934d5b29f28934d356e07ca00024d5b000196499391ca7ca00024d5b29f28024d356ca7ca34d34d5b
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22370621739) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1787592807037) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x59264d35624d58025635648959234d34934d009356489000240000), (unpackWindows 7 3 6 0x1a01a07c529f005280006000140000), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 114410225243208) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22370621739) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1787592807037) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 3584717207
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3122281549f06560a1ea9000028100000008a040028009828000000004000004189100548a0026060002c195828
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa4cac18f4aa932b07b17aa4cac1ec4aa901307b12aa404c1855ea901306150000cac1855ea901307b1
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1246741) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x560c483914c000120c05500004830000983120d5278009542548a0000c08002800050a000b0625429527c195542
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x93d5583255e4f5560cacb93d4983255e4f5260cacb0154983249c055560c92701549832b2c055560cacb
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2539667851559) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107003045437) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x832acac0098560c4c1906240048000), (unpackWindows 8 3 5 0x7aa45549527c9ea0154a9140028000), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1246741) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2539667851559) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107003045437) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 4871117207
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x56b00000a040000002281fd55275f9a0b5549d7e68ad55275f9a15f549d7e68fab404b6500aad012d940aab404b650358280099180000000040000049c9100000a00264a005549d7e68
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5525b2fe92d5496cbfa6aafbafcaa957eaebf2aa4aafbafcaa9fabeebf2aa4b5abafcaa9ad6aebf2aa4002bafcaa9000004c9c555ac0132715016aebf2aa7f5abafcaa9
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59908737) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d6b275d5cab5ac9d7572fabe04b5528aaf812d54aaabe04b552805ac9d75722ab404ca0e8002c9c950afab4000309b5828000302fd5496cbfa55f525b2fe9000a000142aaad013283a
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2aad264ebe3fab4993af8ff55264ed5f2d54993b57eb55264ed5f2ab4993af8c055264ed2757d400274dc055000048357eb275d5cb05300004830000993920d5a800096cb
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4353697871218) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977794043881) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1275c099264e025b27240048000), (unpackWindows 20 3 5 0xfabf557caaffd5aaab455695ac2bf5fd6b5ad4b5a80b557d5faaab5516aa0155ac140028000), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59908737) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4353697871218) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977794043881) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 4874317207
noncomputable def c600tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36ac012d94000000008a0400280099282ab004b6502aac012d9402ab00026462aac00099180000000040000049c9100562c00264636ac0009918
noncomputable def c600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56d496cb7855b50132de1015496cb78715525b2de1dab004cab640550132de1000004c9c54aac0132ad9aab004cab671550132de1
noncomputable def c600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59908737) c600tll c600tlr
noncomputable def c600trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36ad800954a2ab604b552958a800954a2ab6002552aaad800954a000b272542b6ac0000b26aab00000c0b6ac0000302000a0001428aac013283a
noncomputable def c600trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56200025b2d5b50000c270154993b09d5b50009c370154000120c000264e483dab604b552b1630000483560c000120f1550000c27
noncomputable def c600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932792808778) c600trl c600trr
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480421540610) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x99264e025b27240048000), (unpackWindows 13 3 5 0x6d5baab6556f6ac55582ab0ac5958aab6ac55402a80028000), c600t⟩
theorem c600tll_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tll.values = true := by
  decide +kernel
theorem c600tlr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tlr.values = true := by
  decide +kernel
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59908737) c600tll c600tlr (by decide +kernel) c600tll_closed c600tlr_closed
theorem c600trl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trl.values = true := by
  decide +kernel
theorem c600trr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trr.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932792808778) c600trl c600trr (by decide +kernel) c600trl_closed c600trr_closed
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480421540610) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 4877517207
noncomputable def c601tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ac0009a582ab004b65036ac012d9402ab000269636ac00099180000000040000049c91002ab000264600028009928
noncomputable def c601tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56d404d37855b525b2de1015404d37855b50132de10000e488a040000132715015404cb78405525b2de1
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c601tll c601tlr
noncomputable def c601trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad8009552dab60025528aad812d54adab604b5528aac013283a000a0001428002c9c950adab00002c98aad800954a
noncomputable def c601trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56200025b2c055264ec2756d400270dc000264e483560c000120c0550000483562c000120d5b50000c27
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757425333586) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757022642946) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x99264e025b27240048000), (unpackWindows 8 3 5 0xdab6556f6ac155856d402a80028000), c601t⟩
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tll.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlr.values = true := by
  decide +kernel
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trl.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trr.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757425333586) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757022642946) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 4883917207
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb261d0280541d72fe9000a00010280545d72fb9000003c9854a8f831caa12a3e0bc995400000022812a1c0bae5011f40018e6847ea005e48000000001000001261c40000280079202a3403ae50000030e2281
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x545e4c77f43a0005d72ff540000be347d0005f4bc0541e4cd1f47d0001f4bd1a800075cb01500000e0fe8d0000c5e47ea00611c8a8f80eb44a2a3403ca0c8a8702f28322a3e0bad1280001e4c383
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4298456960030) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xc001705e403c8f2602eb01d7261c0038000), (unpackWindows 8 3 5 0x2a3e54691fa950e47d002a00028000), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4298456960030) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 4890317207
noncomputable def c603tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15d5001797800000008a04aad012d940aab404b6503aad012d940aab40026463aad00099180000000040000049c91002ab400264600028009928
noncomputable def c603tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x575496cbba55d50132ee9015496cbba7b5525b2ee9eaba0bcaaa40550132ee9000004c9c54aae82f2aa9aaba0bcaaa7b550132ee9
noncomputable def c603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59908737) c603tll c603tlr
noncomputable def c603trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aae812d54aeaba04b552aaae800954aeaba0025528aae812d54aeab40003098aad013283aeab40000c08002800050a000b2725428aae800954a
noncomputable def c603trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeabc0002f8d5d50009d3756a00025b2fb550000d5f0000993920d5d50000d2757540063da95a300004830154000120c055264ed27
noncomputable def c603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1501762254154) c603trl c603trr
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932657357570) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5c099264e025b27240048000), (unpackWindows 12 3 5 0xeabb5574aaef55aaab455695daabaaed5402a80028000), c603t⟩
theorem c603tll_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tll.values = true := by
  decide +kernel
theorem c603tlr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tlr.values = true := by
  decide +kernel
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59908737) c603tll c603tlr (by decide +kernel) c603tll_closed c603tlr_closed
theorem c603trl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trl.values = true := by
  decide +kernel
theorem c603trr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603trr.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1501762254154) c603trl c603trr (by decide +kernel) c603trl_closed c603trr_closed
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932657357570) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 4903117207
noncomputable def c604tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22812ab004b65036ac012d940562e0000a0400280099280000000040000049c9100c5ca002646158a012d940
noncomputable def c604tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc5ca0000c095b525b2de1c6d496cb7876ac25b2dd1000004c9c5558b81327152ab096cb74405525b2de1
noncomputable def c604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59908737) c604tll c604tlr
noncomputable def c604trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb94c000120f6ad812d54a563604b5528aac013283a000b272542b6ac0000ba6562804ca0e8aad812d54a
noncomputable def c604trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdab0993a97d58800096cb2ab0993a97f1b50009c370000993920c055264ec2756d400270df14800096cb
noncomputable def c604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014915) c604trl c604trr
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089930) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x99264e025b27240048000), (unpackWindows 13 3 5 0x2b1bdab6556f6ac1558562eac531b52b6a01558b940028000), c604t⟩
theorem c604tll_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tll.values = true := by
  decide +kernel
theorem c604tlr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tlr.values = true := by
  decide +kernel
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59908737) c604tll c604tlr (by decide +kernel) c604tll_closed c604tlr_closed
theorem c604trl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trl.values = true := by
  decide +kernel
theorem c604trr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604trr.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014915) c604trl c604trr (by decide +kernel) c604trl_closed c604trr_closed
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089930) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 4915917207
noncomputable def c605tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a04aad012d940fab404b65015f50019e682ab40026463ead00099180000000040000049c9100aaac00264600028009928
noncomputable def c605tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15f525b2fe9015404cbfa55f50132fe9015496cbfa7eaf833caa9000004c9c54aaf833caa9aabe0cf2aa7f550132fd9
noncomputable def c605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59908737) c605tll c605tlr
noncomputable def c605trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfabe04b552aaaf800954afabe0025528aaf812d54afab40003298aad013283afab40000c08002800050a000b2725428aaf800954a
noncomputable def c605trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f550000b670154993b49d5f50009d3756a00025b2c000264e483558c000120d5a300004830154000120d5f50000d27
noncomputable def c605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1510352196978) c605trl c605trr
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932120486658) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x64099264e025b27240048000), (unpackWindows 12 3 5 0xfabf557caaffd5a2ab555595faabeafd5402a80028000), c605t⟩
theorem c605tll_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tll.values = true := by
  decide +kernel
theorem c605tlr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tlr.values = true := by
  decide +kernel
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59908737) c605tll c605tlr (by decide +kernel) c605tll_closed c605tlr_closed
theorem c605trl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605trl.values = true := by
  decide +kernel
theorem c605trr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605trr.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1510352196978) c605trl c605trr (by decide +kernel) c605trl_closed c605trr_closed
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932120486658) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 4922317207
noncomputable def c606tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe488a04aac012d940dab004b650000000022812ab000264636ac00099180000000040000049c9100572800264600028009928
noncomputable def c606tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ac000030256d496cb7879b525b2de157280000c0b9b50132de1dab804cb7440550132de156d404cb78405525b2de1
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1255189) c606tll c606tlr
noncomputable def c606trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe6d4005f988aad812d54adab604b55295b50017e622ab6002552b6ad800954a000b272542b6ac0000ba62ab004ca0e95cd800954a
noncomputable def c606trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ae0000a5f0154993b09d5b50009c3756200025b2d5b50000c27560c000120c05500004830000993920f9b50000c27
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3934995350659) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089930) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x99264e025b27240048000), (unpackWindows 12 3 5 0xdab8ae6f6ad955bdab055615ca736a56d402a80028000), c606t⟩
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tll.values = true := by
  decide +kernel
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlr.values = true := by
  decide +kernel
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1255189) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trl.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trr.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3934995350659) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089930) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 6144717207
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x541e0fb5000000008a0673400ebb509a28001ed40b3400ebb50ccd003aed427340007b50ccd0001ed4000280078200000000040000041871002cd0001ed411940007b50
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11999d769a1000b07da6867399d769a1016675da684b399d769a1cce675da68733980f69a1466603da684b3980f69a1000003c185405980f69a19ce603da68668c80f69a1
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51257985) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x333980eb45a0166783d168b3980eb45a4666001d16a68c800745a9ce603ad168b39800745a9ce6001d168002800040a9cd003db34733400f6cd1000b061d02b339800745a
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb3400f0a3f9a28001d70e7340007a2f9a28000287c0541e0ca1f2a2803c1ece7340000a1fccd0000287d14a00003839a280000e0f28a000038300007830e0d1940000a1f
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579203) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769873898705) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3c0f079e0c01d7061c0038000), (unpackWindows 14 3 5 0x268ccd14466799ce739967301668ca33344e682cd002a00028000), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51257985) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579203) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769873898705) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 8704717207
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d30080310cc400d0300cc00000c003c00fc0
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3333308fc200cf0f3
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 9984717207
noncomputable def c609tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31ff0003130c7cc000000c03300fc0
noncomputable def c609tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020c34f0dfc34c0d3cc7f310037c0d
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c609tll c609tlr
noncomputable def c609trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ff08033c0cfcc23c0bf023308fc2
noncomputable def c609trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33cc0fcfcc00fc03fc0f
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c609t⟩
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tll.values = true := by
  decide +kernel
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tlr.values = true := by
  decide +kernel
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609trl.values = true := by
  decide +kernel
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609trr.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 11264717207
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330830d3008f023f0003100000c03300331
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0f300cf033cccf3f3
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 12544717367
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf023308c020cc430d0c08fc00330cc000000c00f00031
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fcf3f3cc3cf3303ccc3300cf033cccf0f3
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 12544717567
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c23f08f020c34c0233080fc00c4cc000000c03f00331
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cfc03f30fc33cf33c3cc333c0ccc33cccf3f3
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 15104717247
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33034c00d030340331003300031000343cc00c30330c0ccc000000cc0033c00003033cc0
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f300fccc3f0f0cc0c33330ccc333300cc3cc2000cc3c0230c3430020c3083033
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 2) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 15104717447
noncomputable def c614tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c0ccc0000c00c3003c00000003000cc0033c00
noncomputable def c614tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33034c00d0c0340331cf30000fc000c4000d
noncomputable def c614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c614tll c614tlr
noncomputable def c614trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc3cc2000cc3c0200c34c30d0c00830c2
noncomputable def c614trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcc03f330fcc333030cccc330f0cc003f
noncomputable def c614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c614trl c614trr
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c614t⟩
theorem c614tll_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tll.values = true := by
  decide +kernel
theorem c614tlr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tlr.values = true := by
  decide +kernel
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c614tll c614tlr (by decide +kernel) c614tll_closed c614tlr_closed
theorem c614trl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trl.values = true := by
  decide +kernel
theorem c614trr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trr.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c614trl c614trr (by decide +kernel) c614trl_closed c614trr_closed
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 16384717207
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaaa81307b17aaa04c1ec5ea98130615000004c1854aa981306152aa604c1ec5ea9800028100000008a055328009818000000004000004189100000a00260a00003122281
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26f5260cacfabd49832b3c055260c9a79bd4000269eaf500009a701549832b3e65300004830154000120d5378009542000a0001428002c18950a555e0025508000260c483
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1456665002754) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1304c1906240048000), (unpackWindows 12 3 5 0x7aaa5555ea99553555ea9beaf54dea0154a9940028000), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1456665002754) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 17664717227
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x521f2cb2d85800040b62071b0040d2cb2d8201487c01cb6160521f1cb2d85800001881b405000050001d820000000000080000006121c20000001848f0800040d1cb2d820
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x140000202800102d850d710052072d881f401482cb6207d0000123c2140400000076121501070b2d852000000000085010000121c2140400102cb61235
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4518787290240) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x520b6127c7c0148000007030000076121c0c01481d849f1f1487cb2d85928040d1cb6085200015848f2028521f0076164a1487c72d85928040d2cb60852
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x21f58b2cb2d8d03481cb2cb6321f5872cb2d8d03482cb2cb6321f5800072d8d03480072cb630052076127cfc01482d849f3f00000b6123d0c87d60072cb63
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22238731043) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23104440330) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xb6202cb6072d800760b6121d849848f2cb2c72cb0072d84870001c0000), (unpackWindows 6 3 6 0x1487c0010010340148000140000), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4518787290240) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22238731043) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23104440330) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 17664717247
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1516adbdd400756ded65015075dbdd400000f681500010388a0400069a2281001cbb7b594a8ed6d5b482a3a03aed20a8eaed5b4800016f65c5000000001000001681c4000007b4d100000a001ec800000002281
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x11d95ab6afb4764001d76d1d91d76afb01516f6badc002aedeca3000b5b7b28c0005bda6bb00007b40e0ca8ed6de96a01500000e0ca8e80f6942000b681d028002fb4d40a2a3abb7a5a80541ed0e9f
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089674) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2b6f2edeb7b56ad8ebb00f6adaabb54f687b4d01d7681c0038000), (unpackWindows 4 3 5 0x2a3a02a00028000), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089674) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 17664717287
noncomputable def c618tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8cad6ba482a3203ae920a8c9d6ba4803b275ae920000535771400000000400000520710000014d344000028007a20
noncomputable def c618tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d20740a0150b5d35940072d74d65000a000102800000f481500000008a0400040e22810001a688a040541d74d65
noncomputable def c618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63532612168) c618tll c618tlr
noncomputable def c618trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ae9aba301500000e0c0001e9038301507a4327ca8cad7496a2a3203d2508a8c9d7496a03b275d25a80ecad7496a
noncomputable def c618trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x72e9acdf766475ad74d1992d6b5d37664b5ad74dd9900eb5d30000ba69aed19900075d3466403ad74d1991d6b5d3
noncomputable def c618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22597446839) c618trl c618trr
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 758436874) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5d34b5d0eba00f43d214d356b59d6b01d7481c0038000), (unpackWindows 6 3 5 0xec9519001c02a00028000), c618t⟩
theorem c618tll_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tll.values = true := by
  decide +kernel
theorem c618tlr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tlr.values = true := by
  decide +kernel
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63532612168) c618tll c618tlr (by decide +kernel) c618tll_closed c618tlr_closed
theorem c618trl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618trl.values = true := by
  decide +kernel
theorem c618trr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618trr.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22597446839) c618trl c618trr (by decide +kernel) c618trl_closed c618trr_closed
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 758436874) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 17664717327
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x176d20540541d74d6500017708a04000000228100010388a0400000f48152a3203ae9200028007a20000babb68800006aee10000000000400000520710000014d5dc50a8cddaba48
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4664001d74d1996aed5d3000aba6ae8c0541e90c9f0150da4327c05453576bb00007a40e0ca8cddb494201500000e0c002eaee40a000a0001028002d20740a2a3203d25080003690383
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22604631397) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xba6a9abddb46ae875d007a36903d21abbb576ddab01d7481c0038000), (unpackWindows 4 3 5 0x2a3202a00028000), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22604631397) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 17664717347
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x158b5d3594002800040a000003d205400040e22810001abb8a040541d74d652b32b5ae920a8c80eba482b3275ae9200005357714000000004000005207100000a001e8800000002281
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6664b5ad74c0562e9acdf666403ad74c002ae9abb34664001d74d9991d6b5d301507a4327c054000038300007a40e0cacc9d7496a000b4d5d8e8a8c80f49422b32b5d25a8002ae9aba3
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757101578) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5d354d5d6ba1d7401e87a416b59d6b01d7481c0038000), (unpackWindows 6 3 5 0xacc9519015802a00028000), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757101578) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
