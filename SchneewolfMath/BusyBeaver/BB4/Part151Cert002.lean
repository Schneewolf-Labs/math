import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c104M : Machine 4 := unpackMachine4 17728396677
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2acc000dc54000000328100015d24a04002e2baba4000000006016628000180000a0001630ab30000281
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4658c631541193b18c552de4ec631541190dd8c550000ec575140006315d45046401bb154b790dd8c55
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685594157) c104tll c104tlr
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16f8c62b2c05bbb18acb00238c62b2c0088dd8acb00018ab225c055806ea9b0022ec62b2c00062ba483016eec565a805be31596a0022ec564c8002e31565d01560000c080088dd593200238c564c80003aac897
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788498844757) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x315d63187630376318abb151baa01b80018000), (unpackWindows 6 3 5 0x5b8011015655980028000), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685594157) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788498844757) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 19008396677
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1abd7914b990dd7d552acc000dc540028dd762d0000ebd7914ab300002810000000ca04002800058c000000006016628000180000b7af32900005789281
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x172ebeaf2c05ceafabcb015601bae6c0088dd7ab300237d5eacc0005ebc4830000ebb225c05cbaf5972000b7d5d99405580003020173abd65c80006aec897
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797084843349) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f5e6afa75f57d5c6ebeaf575ea01b80018000), (unpackWindows 5 3 5 0xb9015655980028000), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797084843349) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 22848396677
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb780d94a4d2de0ca529340028d935250001353ca04a9300036152de001b2934002d26abbc2a4c0000a04002800048c000000006012628000180000ac9aaef00000003281
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16eca5270c05bd2949c3000149a9e5c054806c99b016e365270c05bb29382a016f4a4e0a80548000302000aca4d574002d29355d016e364e0a8000326a797
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788213090893) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14a5194a0d94a526ca4c6c9806ca4d4c9a80018000), (unpackWindows 5 3 5 0xb7015254980028000), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788213090893) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 24128396677
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9ee8000dc54a9300037152ee8000dc5400033992819ee80000a0400000032819ee80001437749e59cde4dd2601bb790002e59cde4000a00012300000000180498a00006037428000180dd26002b790a930000281
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x27bb732ce45000dccb3914bbb732ce452eececb39167bb2b2ce45000cecb39167bb3b2ce45000cacb3914bba33999b19ee8ce666c4bba0dd99b12ee805666c67ba01599b19ee837666c4bbb2b2ce45
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685610533) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5df32ca720176ecb29ca93dbb2ca720176acb29c805de591b52a4f79646d4a93dab2ca72a4f600028a8054800030200019644c08002b39966d000a37659b77498dd966ddd26ce659b693d8003a3a
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x293de59ccdba4f601bb34c05de59ccdba4f6002b34cbba732c8cf9ee9ccb233c05d806ecd32ee8ecb233cbba2b2c8cf9ee8acb233c054806ec9b0000ecb225c000732c8970001967326e7ba3b2c8cf
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2834128095858) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3799302641261) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x196719cc8dd902b201bb9963b2c565800280018000), (unpackWindows 9 3 5 0x527b01773dd0bba6e93015254980028000), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685610533) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2834128095858) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3799302641261) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1155596677
noncomputable def c108tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30f033c333000c303030c0f30
noncomputable def c108tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf333c3cf3c3c00f303c30f033c
noncomputable def c108tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c108tlll c108tllr
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc037ff100373f133c7cf13fc40f1c0c73313ff0cfcf3f33fcfff30f1
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3038fc2ff08cc2030b0c2f308f02300bc020f3730d03370cdcf37f02
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccfc33c0ccc330ccffcef338fcec338f0efc380ce3338033
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108tlll_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tlll.values = true := by
  decide +kernel
theorem c108tllr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tllr.values = true := by
  decide +kernel
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c108tlll c108tllr (by decide +kernel) c108tlll_closed c108tllr_closed
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 1158796677
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f3c33f0ffc33c0ff000c0c303cc0c3c
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cdc03430dc3c73f1003730d
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33bc0efc380ce330bcc2fc080c2c30bfc2
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0ccc33f33bfce00cfc33
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1161996677
noncomputable def c110tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc40f1c0c4ffc00c43313cf0ff030f0f3000c0c3033c0cfc
noncomputable def c110tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00830200083cdcf37002033430dcc3400d0fc73f1c0370cd
noncomputable def c110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c110tll c110tlr
noncomputable def c110trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3bf0ef03800ec03830ecf0bcc20f0b0c2fc080c2330bfc2
noncomputable def c110trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330cccc33f0cf33300cf3ceff3bccec338cce0f3b033
noncomputable def c110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c110trl c110trr
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tll_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tll.values = true := by
  decide +kernel
theorem c110tlr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tlr.values = true := by
  decide +kernel
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c110tll c110tlr (by decide +kernel) c110tll_closed c110tlr_closed
theorem c110trl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trl.values = true := by
  decide +kernel
theorem c110trr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trr.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c110trl c110trr (by decide +kernel) c110trl_closed c110trr_closed
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 1171596677
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a4c0000a040003a2a694000148a9a50002800048c000000006012628000180000148a8600002d22a48c
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a654a52914a993a94a450364ea52914a990dd4a450001150ca04a930003715036401ba9140d90dd4a45
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c111tll c111tlr
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1b4a5232c006ba948cb01534a5232c0068dd48cb00014a454d8054806e89b0152ea5232c006d29192a001aea464a8054d29192a001a37464a80548000302000a3745498002d2915260152ea464a80003a91536
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58337086021) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x294a3a941ba94a45d488dd100dd48a80018000), (unpackWindows 5 3 5 0xd015254980028000), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58337086021) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1174796677
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce94a5140003a2c715000d163a49400331d29452acc0000a040000003281000000006016628000180000a0001630ab30003715
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1294a26c055806e89b0000c74a26c0003a5289b00012944c080028dd162e01560000c0800031c93020000e944c08000458e483
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 883239237) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a5274a4c7486e8c58e00dce8b00018000), (unpackWindows 4 3 5 0x15655980028000), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 883239237) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 1177996677
noncomputable def c113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc40f1c0c4ffc00c43313cf0ff030f0f3000c0c3033c0cfc
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc0200083cdcf37002033430dcc3400d0fc73f1c0370cd
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c113tll c113tlr
noncomputable def c113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3b30e303800ec03bc0ef30b0c2330bf02cc08f02030bfc2
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330cccc33f0cf33300cfcceff3b0cefc380ce333b033
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tll.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trl.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 1187596677
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0334f002f00c400f1f0037f03c3ccf0303c000c330303c0f3f33c
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf333fcccffcfe3c0cff033fc3f83cfefc30830fe3c3f8fcfe
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 1193996677
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f3c33f0ffc33c0ff000c0c303cc0c3c
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cdf0080cdc3343cdc03430dc3c73f1003730d
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3fbc3e3cfbf3ef30bfc2030b0c23308c3e
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0ccc33f3fbffe00cfc33
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 1203596677
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfe3cccfc0cd3c00830fe00ff3c031000c330300c0f000f1
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3f00), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 1206796677
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce94a5140003a2d715000d16ba49400335d29452acc0000a040000003281000000006016628000180000a0001630ab30003715
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1294a26c055806e89b0000d74a26c0003a5289b00012944c080028dd16ae01560000c0800035c93020000e944c0800045ae483
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 883239237) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a5274a4d7486e8c5ae00dce8b40018000), (unpackWindows 4 3 5 0x15655980028000), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 883239237) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1209996677
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc40f133f0ffcc0c4ff030f0f3000c0c3033c0f3c
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc080c20f373cdf00b30d033700dcfc400d0c370cd
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfefcf80fec3f8fc2ff083c2330bcc2cf0bc3e
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf33300cf033cff8ffefff8c33
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 2496396677
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf0033cc0cf3003c000c33030000f0303c
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00bc0cd0c008c00df00c400f1c03c4c0cd
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c119tll c119tlr
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf33fcccf0f33f0ccff033c0ccf3333f00cf3cccc00cf0cccf30c20c0cf3033cccccc0cf
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 3776396677
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5580003022acc000dc54056006ea4d00203752974ab30000281000000006016628000180000a00016300000003281
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xea52f0c0028dd362f000a3752ecc0003a97817000174a520c00052e948300014a5d20c055806e99b
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38966403) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x52977528375003752e9ba5294a40018000), (unpackWindows 4 3 5 0x15655980028000), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38966403) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 8896396677
noncomputable def c121tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a4c0000a040003a2a694000128a9a50002800048c000000006012628000180000128a8600002ca2a48c
noncomputable def c121tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a69294a514a9a3a529450368e94a514a9a0dd29450001150ca04a930003715036801ba5140da0dd2945
noncomputable def c121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c121tll c121tlr
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1b294a34c006ba528d30153294a34c0068dd28d30000e9454dc0004a515370152e94a34c0028dd1527001b29468a8054806e89b001ae9468a80548000302001a37468a8054ba51a2a015329468a8002ca51527
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58596862277) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x25293a521ba52945d288dd100dd28a80018000), (unpackWindows 5 3 5 0xd015254980028000), c121t⟩
theorem c121tll_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tll.values = true := by
  decide +kernel
theorem c121tlr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tlr.values = true := by
  decide +kernel
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c121tll c121tlr (by decide +kernel) c121tll_closed c121tlr_closed
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58596862277) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 15296396677
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0334f002f00c400f1f0037f03c3ccf0303c000c330303c0f3f33c
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcffff3fcf0fffc3fc3cff3cccff333fc308f033fc0cc30ff
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 22976396677
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc3cff033ccf33303ccc03f300f3400f1f0334303c000c33030f00c4f002
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3f00), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 10269228677
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc0e003cc02000b002f0080fd03c70f100c403030c0c3cc0c70fd
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 23069228677
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c403dc0f703100c0c3030f00f1
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff308c0e00ff0c2300bc020308cc2
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 10301228677
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc3e033cf020c0b302fc0b0fdc3c40fdc0c403030c0c3c03c7c02
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 23101228677
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3e03fcfc20f0b3c2ff0b0fdc3c40fdc0c403030c0c3c03c7c02
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 10291636677
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc03cf0cff00f833fd3c008333e003c40cfcf00c4f0f0000c330300c0f3c0fd
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 20509236677
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54830fb98000b8c3d2300003f0f89400018c3e250002800048c00000000601262800018000018c3c600002830f48c
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x49aa00030b8002e1f76a501520000c0800061e32812a4c002eb30a9300002810000000ca04a930003995
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 773765812) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8e318c3e0152fc630f8008bf18c3e01538c630f80548318c3e016b8c3f0b80548018c3e002387e30f80088318c3e
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15b8c3d77c002e1f87d7015a0c3d77c00063187c7000a0c61e9c002e3187a70000fc61f1ca9300187d7
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1265270523279) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24296619054) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xc630fc6018c61f800318c3c1878000), (unpackWindows 4 3 5 0x15254980028000), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 773765812) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1265270523279) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24296619054) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 20538036677
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1c3c40fc00c0c3030f30fc
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f80fec3f8fc2f0083c2cf0bfc2
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 20541236677
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f1cff0ffcfff30f1
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f8c3ef0f8cfe3ff7ffdc3f43fdcff7c02
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccfffff8c3f03ffcff
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 23066036677
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0cec338f020c0b302fc0b0fdc3c40fdc0c403030c0c3c03c7c02
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 23091636677
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c33f3cfccfc0ff000c0c300fc3ff0
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f13ff3ffcc0c70f1
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c133tll c133tlr
noncomputable def c133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc3e03fb0fe3ff7ffdc3f43fdcff7c02
noncomputable def c133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffffe0ffb3fe3ff8c3f
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trl.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trr.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 23094836677
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcc0c4cfc00c0c3030f3cfc
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7ff10fc73f13fc40fd
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec3f8cfef3fbc3e3ff7ffdf0080fe
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f3ffbffe30fccff
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 23098036677
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0fec3f8fc20f0b3c2ff0b0fdc3c40fdc0c403030c0c3c03c7c02
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 24448436677
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fcfc30f0f3c3ff0f0fdc3c40fdc0c403030c0c3c03c7c02
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 24704436677
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0ffc0ff3c008f3c23cf0fc031003c4303c000c330300fcf3c0fd
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 25088436677
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffdf00bcfdc3f4cfd3ff40f1c3c4c3c00c0c30c0c40fd
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffff3cfccff330ff0ff
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 2573252677
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x134500002810000000ca040fc80734ec03e801cf6a329c80714ec2a4c0000a0400046ed794015201c6e628a28000180000000006012628000180000a000123329a0071da8
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca68000143c0fa007155f001e38de8d93948003a467e52000e939f948e3bcd1001e39ef345f4500039c54d14000e2540028e376a54e5238ef3440548000302
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726654793877) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3700e601c40018000), (unpackWindows 12 3 5 0x3f394e40fa6534001e9a29f94a729015254980028000), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726654793877) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 3853252677
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32812a4c0000a064a3000028154ae01c5351f250071a984cae01c5351f2b80714d44c9401c6a6000046ad794015201c6a614628000180000000006012628000180000a00012315250071a98
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x92a4000143c0f900715577c94000e5180078e3593695d2000e51ae99000050f4c940000c080f90e35ba901520000c0ae990e35ba9928c000e2540028e356a592a438d6ea55250000302
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726654793877) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6a01c40018000), (unpackWindows 16 3 5 0x7caea95d32b81f292a574c8007be4a5494992a57480a9928c54980028000), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726654793877) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 7693252677
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15201c6a6000046ad7940000abb5e50002800048c0000000060126280001800000abb4600002aaed48c
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a4c000e25400000032810001768ca040078e2abc8001ea52af20054c54abc8001f152af20a930000281
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22726093768) c141tll c141tlr
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3e438a957c0f9454a55f2a6438a957c0f9294a55f03e401c555ca99294a55f2a65152957c054c5579360152a55e4d8007a95793601520000c08002a9576a50000a55daf400045576bd001e38d64d8007c557936
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685987493) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22aba9571c6a01c55768e2a8a94a5280018000), (unpackWindows 5 3 5 0xf015254980028000), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22726093768) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685987493) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 8973252677
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc40ffcf00c433313cfc0fff0000c330303c3c0303c
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf0ff38c0cf30f3cf002f03f433fd0fff433ce
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 15373252677
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcd160000a0699a0071cac03e801cf2b0a930000281000a000123000046ed794000000006012628000180a2ca00006000548071b98
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e801c577f34c8003a467d32000e93a99a000058f7d16000e71405480003022a4c000e2573458003895000a38dda940078e37a36
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6e01c40018000), (unpackWindows 10 3 5 0x334cbe99a66807d0007e68b015254980028000), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 16653252677
noncomputable def c144tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19bb5e50002e6ed48c00011ab5e5000066ed180000000006012628000180598a0000600002800048c
noncomputable def c144tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f1ae6f21725c6b9bc87c971ae6f20054c6b9bc84c9601c6a617258071a987c9601c6a61325c6b9bc8
noncomputable def c144tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683261592) c144tlll c144tllr
noncomputable def c144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3e438d72b4a990e35cad92e438d72b4002d7376a592cc000e2540028e356a5000b7cdda940005da328192cc0000a040000003281001f9be6f21325e6f9bc85c979be6f21f25e6f9bc82a4c0000a04a930003895
noncomputable def c144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22790773704) c144tll c144tlr
noncomputable def c144trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1520000c0800057376bd00017cddaf64b95f37cad92e55cdf2b40f95737cad2a657cdf2b40f95f37cad
noncomputable def c144trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c9638d659972580039467c96000e518054df37936001e38d64d8054d737936001f5cde4d8007df37936
noncomputable def c144trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590614295298) c144trll c144trlr
noncomputable def c144trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3e59be577ca9966f95df92e59be577e4b946b95df03e401c575ca9946b95df03e51ae577e4b9000058f5c977cde599f25df379667c975cde599f258e359664c975cde599725d7379664c977cde59a4b900715d7
noncomputable def c144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590629194086) c144trl c144trr
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728356846765) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x66f98d737cdeb9b8e3500e39bb40018000), (unpackWindows 12 3 5 0x3e525c8a99000f7c96b92d32580a992cc54980028000), c144t⟩
theorem c144tlll_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tlll.values = true := by
  decide +kernel
theorem c144tllr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tllr.values = true := by
  decide +kernel
theorem c144tll_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683261592) c144tlll c144tllr (by decide +kernel) c144tlll_closed c144tllr_closed
theorem c144tlr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tlr.values = true := by
  decide +kernel
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22790773704) c144tll c144tlr (by decide +kernel) c144tll_closed c144tlr_closed
theorem c144trll_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trll.values = true := by
  decide +kernel
theorem c144trlr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trlr.values = true := by
  decide +kernel
theorem c144trl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590614295298) c144trll c144trlr (by decide +kernel) c144trll_closed c144trlr_closed
theorem c144trr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trr.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590629194086) c144trl c144trr (by decide +kernel) c144trl_closed c144trr_closed
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728356846765) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 20493252677
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03f400f103fc43ffc0cff00ffcf00c4fff003fc03ff00cfc00030cc0c0f0f03cfc0303c
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff0ffccffff03ffc03f303fcc3ff0ff3833ce3cf38f00203ff43ffd3c338ffce
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 21773252677
noncomputable def c146tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7bee01c72b32fb8071caccdf201c6a62f9b8000cac03ee01c72b000046ad794015201c6a632628000180000000006012628000180000a0001231f7c8071a98
noncomputable def c146tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa930003895be4c000e254a930000281be4c0000a040000003281be5f1ab5f71f7cc6ad7dc03df1ab5f71ef7c6ad7dccbdf1ab5f7337cc6ad7dc
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2087376860) c146tll c146tlr
noncomputable def c146trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32fb8e356e5be6e38d5b96f978e2bbc903ee38d5b95efb8e356e503de38aef25ef78e2bbc97df2002ef2737c800bbc9001e38aef272f78e2bbc9
noncomputable def c146trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef900715d7cbe401c575df7c8003946be64000163c0f900715d77bde38d64db2f78e35936cdf20000c080078e3593603de38d64daf978e35936
noncomputable def c146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796802) c146trl c146trr
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685987493) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6a01c40018000), (unpackWindows 16 3 5 0xcdf2fbe6f9be5f77bee07def97e5ef7bde07bc00780a9be4c54980028000), c146t⟩
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tll.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlr.values = true := by
  decide +kernel
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2087376860) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146trl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trl.values = true := by
  decide +kernel
theorem c146trr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trr.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796802) c146trl c146trr (by decide +kernel) c146trl_closed c146trr_closed
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685987493) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 23053252677
noncomputable def c147tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff03ff03ffc0303c0cfc0f3f0000c330303c3c00ff0
noncomputable def c147tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff7c0fd30ff7c3fd03fc7c03d0fff3c031003c4c0fd
noncomputable def c147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c147tll c147tlr
noncomputable def c147trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c338f3c20ff08ffc23c008f0c233ff7cffd0fff433c2
noncomputable def c147trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffcc3fff0ffccffff00fcc0ff3cf383fce3ff3bc0ff
noncomputable def c147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c147trl c147trr
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c147t⟩
theorem c147tll_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tll.values = true := by
  decide +kernel
theorem c147tlr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tlr.values = true := by
  decide +kernel
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c147tll c147tlr (by decide +kernel) c147tll_closed c147tlr_closed
theorem c147trl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147trl.values = true := by
  decide +kernel
theorem c147trr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147trr.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c147trl c147trr (by decide +kernel) c147trl_closed c147trr_closed
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 2605252677
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f40ffcf00c400f13cfc0fff0000c330303c3c0303c
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c3ffe3c33cf3cf0fff4f002f0ff433fdf3ff433fe
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 3885252677
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32812a4c0000a066a3000028154ee01c5351f350071a984cee01c5351f3b80714d44cd401c6a6000046ad794015201c6a614628000180000000006012628000180000a00012315350071a98
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9aa6000143c0f980715577cd4000e7180078e359b69dd2000e71ae99800050f4cd40000c080f98e35ba901520000c0ae998e35ba99a8c000e2540028e356a59aa638d6ea55350000302
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726654793877) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6a01c40018000), (unpackWindows 16 3 5 0x7ceea9dd33b81f39aa774cc007be6a54d499aa77480a99a8c54980028000), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726654793877) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 7725252677
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03df03f7c0310fcf00ffc003c4fff00c0f0f0f0000c330303cfc0333c
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0cff83ffe3c33cf0c23cf083ffd0cff7cffd3c008ffc2
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 15405252677
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcd560000a06b9a8071cac03ea01cf2b0a930000281000a000123000046ed794000000006012628000180aaca00006000548071b98
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ea01c577f35c8003ac67d72000eb3ab9a800058f7d56000e71405480003022a4c000e2573558003895000a38dda940078e37ab6
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6e01c40018000), (unpackWindows 10 3 5 0x335cbeb9ae6a07d4007e6ab015254980028000), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 16685252677
noncomputable def c152tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1735c6b9bcc7cd71ae6f317358071a987cd601c6a62f358071a98000a000123000046ad794000000006012628000180598a00006000548071a98
noncomputable def c152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a4c000e254a9300002819acc0000a0400000032815def1ae6f31f7bc6b9bcc001f1ae6f326bbc6b9bcc03ef1ae6f32f7bc6b9bcc
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3244250864588) c152tll c152tlr
noncomputable def c152trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7cd6000e71805480003025cd60000c080078e359b65de638d72b5f798e35cad000a38d5a966b98e35cad03e638d72b6f798e35cad
noncomputable def c152trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbde601c575c0f980715d75de601c575df7980715d77dee38d679af7b8e359e69aee38d67980fb8e359e65dee38d679a6b9800058f
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3244176718278) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2659390077077) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6a01c40018000), (unpackWindows 19 3 5 0x17bddf7baef703ef35def79bef35de607ce6b9800fbcd6f9ad73580a99acc54980028000), c152t⟩
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tll.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlr.values = true := by
  decide +kernel
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3244250864588) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trl.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trr.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3244176718278) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2659390077077) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 21805252677
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffcf0ff3cffc33fe0fff4f0020fffbc0fdf00c400f10c0f00030cc0c0f3f003ff033fd
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 23085252677
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcf3ff0cff83ffd3c0083ffe003c40ffcf00c4f3f0000c330300c0f3c0fd
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 77260677
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c0c3030f3cfc
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc02f0380fdcfc4ff1ffc70fd
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 141260677
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4cfc00c0c3030f3cfc
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc02f0380fdcfc4ff1ffc70fd
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 205260677
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4cfc00c0c3030f3cfc
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003000bc02f0380fdcfc4ff1ffc70fd
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 269260677
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4cfc00c0c3030f3cfc
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0e000f0fd3fc7ff103f7c02
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 525260677
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4cfc00c0c3030f3cfc
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc02f03b0fd3fc7ff103f4c02
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 717260677
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c0c3030f3cfc
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f0380fdcfc4ff1ffc70fd
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 845260677
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4cfc00c0c3030f3cfc
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02f03b0fd3fc7ff103f4c02
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 909260677
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4cfc00c0c3030f3cfc
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f03b03330cf0fd3fc7ff103f7c02
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
