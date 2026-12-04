import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c187M : Machine 4 := unpackMachine4 10245283497
noncomputable def c187tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x3ee97cd9eb46b297cd9eb43ee96cd9eb472a00035e8882a00035e886b296cd9eb43ee8003426494a800026280e5000332406a680000600000000006001a20000060074a8000262800381994a70
noncomputable def c187tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x3a6ad9b1072a16cd5b4874f81af86f074fa6ad86f094fa6ad86f094f81af86f03f201af9ac80e996cd5ad83f226ad9ac86b28003a2bc6ac26ad9ac86ac01af9ac80e997cd5ad8
noncomputable def c187tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4322884821692) c187tlll c187tllr
noncomputable def c187tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x3f066ad64a16ae41af64a1001e6ad889972d4003446982d400344696ae66ad64a10000ca52c3900016cd2c390000003080172a17cd5b4882a17cd5b480e340032021001c1993851
noncomputable def c187tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0xe7d7cd6d2100001840e026b297c38cf96b296c38cf93ee97c38cf90e7d6cd6d2172d57cda4c182d57cda4c172d56cda4c13ee80138ca96b280138ca982d56cda4c13ee96c38cf9
noncomputable def c187tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4330429047969) c187tlrl c187tlrr
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8976864205640) c187tll c187tlr
noncomputable def c187trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x1e6b64c7e3ee800a5486001d6cd3e5a82d4000344e001cca53e5a001d7cd3e5a00016c41c1e001c1902836001c0031a1200026960e020e34000100e0000c9c1c1e72d4000344e
noncomputable def c187trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0xe7d7b2910672d66ad950e0e7e1c682ea82d57b260e60e7c9c682ea0e7d6b2910672d56b260e682d56b260e66ae66d250d66ae41a250d63f041a250d63f066d250d672d57b260e6
noncomputable def c187trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 995385504918) c187trll c187trlr
noncomputable def c187trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x82d61c6732a0e7e6ad753682d49c6732a3f057c36b1a72d49c6732a72d61c6732a6ae56c36b1a3f056c36b1a6ae40136b1a72d41af950e82d41af950e3f040136b1a6ae57c36b1a
noncomputable def c187trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x753c1af7937953c1af7937753e6ad79377544000140f9544000140f953e6ad79373ee800a55466b2800a55463ee97bc7d3e3ee96bc7d3e6b296bc7d3e6b297bc7d3e7484000140f
noncomputable def c187trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 995386946870) c187trrl c187trrr
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8991089202446) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 311823874) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 7 0x17cd5b357c35b0c1af9ab4ca50664013000c000), (unpackWindows 10 2 7 0x6b28fc13ee9ab982d5cb50e7c38d001c000), c187t⟩
theorem c187tlll_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tlll.values = true := by
  decide +kernel
theorem c187tllr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tllr.values = true := by
  decide +kernel
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4322884821692) c187tlll c187tllr (by decide +kernel) c187tlll_closed c187tllr_closed
theorem c187tlrl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tlrl.values = true := by
  decide +kernel
theorem c187tlrr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tlrr.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4330429047969) c187tlrl c187tlrr (by decide +kernel) c187tlrl_closed c187tlrr_closed
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8976864205640) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trll_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trll.values = true := by
  decide +kernel
theorem c187trlr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trlr.values = true := by
  decide +kernel
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 995385504918) c187trll c187trlr (by decide +kernel) c187trll_closed c187trlr_closed
theorem c187trrl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trrl.values = true := by
  decide +kernel
theorem c187trrr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trrr.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 995386946870) c187trrl c187trrr (by decide +kernel) c187trrl_closed c187trrr_closed
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8991089202446) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 311823874) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 11653283497
noncomputable def c188tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc0c3f0f0fc00ff0f03c003f0000c3c030303c303f0
noncomputable def c188tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0130007c001f0c07c3fcf3fc3c03cf03f3cffc
noncomputable def c188tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c188tlll c188tllr
noncomputable def c188tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc1fcf040fc1f3f0733c13c307f0c10cf04f3c1
noncomputable def c188tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332fc0c8fc32ff0cb30323ff07ffc10c0c8f032
noncomputable def c188tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c188tlrl c188tlrr
noncomputable def c188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c188tll c188tlr
noncomputable def c188trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff20cfcbf3f20ffc830f203cc8ff32ffccbf0f2
noncomputable def c188trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0e03c3bcf0e0fc38f30efc038330eccc3bf30e
noncomputable def c188trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c188trll c188trlr
noncomputable def c188trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0033ff3bffcecc00cf3ceffc38f0cefc33bf3ce
noncomputable def c188trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcff3c3f30cfccf3f300f3f00ffc03f003fc30f
noncomputable def c188trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c188trrl c188trrr
noncomputable def c188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c188trl c188trr
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcfcc3f00), c188t⟩
theorem c188tlll_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tlll.values = true := by
  decide +kernel
theorem c188tllr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tllr.values = true := by
  decide +kernel
theorem c188tll_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c188tlll c188tllr (by decide +kernel) c188tlll_closed c188tllr_closed
theorem c188tlrl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tlrl.values = true := by
  decide +kernel
theorem c188tlrr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tlrr.values = true := by
  decide +kernel
theorem c188tlr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c188tlrl c188tlrr (by decide +kernel) c188tlrl_closed c188tlrr_closed
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c188tll c188tlr (by decide +kernel) c188tll_closed c188tlr_closed
theorem c188trll_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trll.values = true := by
  decide +kernel
theorem c188trlr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trlr.values = true := by
  decide +kernel
theorem c188trl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c188trll c188trlr (by decide +kernel) c188trll_closed c188trlr_closed
theorem c188trrl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trrl.values = true := by
  decide +kernel
theorem c188trrr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trrr.values = true := by
  decide +kernel
theorem c188trr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c188trrl c188trrr (by decide +kernel) c188trrl_closed c188trrr_closed
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c188trl c188trr (by decide +kernel) c188trl_closed c188trr_closed
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 11909283497
noncomputable def c189tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0c0f0f03c3c330000c3c030f30c3cf30
noncomputable def c189tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3cff0f00f00ff000fc0c3f0f0fc0cff0
noncomputable def c189tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c189tlll c189tllr
noncomputable def c189tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c307cffc00307ccfcf0cf3cf3cf03f3c3fc
noncomputable def c189tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8033203cc83fc10cf04f3c103f04ffc1
noncomputable def c189tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c189tlrl c189tlrr
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248892) c189tll c189tlr
noncomputable def c189trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc38f30e03c38fc0e0cfc83ff23c038330e
noncomputable def c189trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f00cf003cf00cffce3c338fcce3cf3b3003
noncomputable def c189trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c189trll c189trlr
noncomputable def c189trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf303fc00fcc03f33c3cfc0f30c3cf30f3fc3
noncomputable def c189trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0ff0c3f330ff3c3f30cf
noncomputable def c189trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211983) c189trrl c189trrr
noncomputable def c189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c189trl c189trr
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c189t⟩
theorem c189tlll_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlll.values = true := by
  decide +kernel
theorem c189tllr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tllr.values = true := by
  decide +kernel
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c189tlll c189tllr (by decide +kernel) c189tlll_closed c189tllr_closed
theorem c189tlrl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlrl.values = true := by
  decide +kernel
theorem c189tlrr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlrr.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c189tlrl c189tlrr (by decide +kernel) c189tlrl_closed c189tlrr_closed
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248892) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189trll_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trll.values = true := by
  decide +kernel
theorem c189trlr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trlr.values = true := by
  decide +kernel
theorem c189trl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c189trll c189trlr (by decide +kernel) c189trll_closed c189trlr_closed
theorem c189trrl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trrl.values = true := by
  decide +kernel
theorem c189trrr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trrr.values = true := by
  decide +kernel
theorem c189trr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211983) c189trrl c189trrr (by decide +kernel) c189trrl_closed c189trrr_closed
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c189trl c189trr (by decide +kernel) c189trl_closed c189trr_closed
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 12293283497
noncomputable def c190tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x1e7a0018c8f000014632318d801e7a0000c8f0000f4631918d8000f4001918d8000f4031918d800014032318d8000f4000038d801e6a031914c401e6a631914c401e6a000034c4000000000018001e6a0000018001e6a001914c400014000718d8
noncomputable def c190tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xf300191b69000f303191b690000763231b510000000e31b510000703231b510000064631b5101e796318ce3901e790018ce3901e790318ce39000f300003b2901e7a6318c8f0000000000320101e790000ce390000700071b51
noncomputable def c190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33509386799344) c190tll c190tlr
noncomputable def c190trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x7646319da0000763236a4e0000700e319da0000700076a4e000f303231546000f3632315460000703236a4e0000064636a1e00007000039920000000e36a1e000008c6363820000000064382000001c636382000f30000050e000f300071546
noncomputable def c190trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x3cd490318c6473cd496318c6473cd490000c647000f30318ecab000f36318ecab3cd490018c64701e6a6318c72701e6a0018c72701e6a0318c7273cd490000060f000f30319cd66000f36319cd6601e6a0000c727000f30018ecab
noncomputable def c190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1043678743910) c190trl c190trr
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1045339642729) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x64631632310323100e31631910319100191000716318c0318c0018c0000c0000300000), (unpackWindows 4 4 5 0xf301e6a0000700000), c190t⟩
theorem c190tll_closed : every (GhostNGram.checkLocal c190M c190S 3) c190tll.values = true := by
  decide +kernel
theorem c190tlr_closed : every (GhostNGram.checkLocal c190M c190S 3) c190tlr.values = true := by
  decide +kernel
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 3) c190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33509386799344) c190tll c190tlr (by decide +kernel) c190tll_closed c190tlr_closed
theorem c190trl_closed : every (GhostNGram.checkLocal c190M c190S 3) c190trl.values = true := by
  decide +kernel
theorem c190trr_closed : every (GhostNGram.checkLocal c190M c190S 3) c190trr.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 3) c190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1043678743910) c190trl c190trr (by decide +kernel) c190trl_closed c190trr_closed
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 3) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1045339642729) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 12549283497
noncomputable def c191tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0003c0c0f0f03c3c330000c3c030f30c3cf30
noncomputable def c191tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33cf3fc3c03cf30f00ff000fc0c3f0f0fc0cff0
noncomputable def c191tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c191tlll c191tllr
noncomputable def c191tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c100304f0c13f307c3fcf03f030fcf33f3cffc
noncomputable def c191tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f203cc830f20f3c8ffc13cf040fc10ff040332
noncomputable def c191tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c191tlrl c191tlrr
noncomputable def c191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249660) c191tll c191tlr
noncomputable def c191trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcce0fc38ff0e3c338f30e3c038fc0e0cc380f0e
noncomputable def c191trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f33f0cf3333cfcccf0333ff380033cc0cf3c33
noncomputable def c191trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c191trll c191trlr
noncomputable def c191trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0fcc03cf00ff303fc00fccfcf3ff30003c300f
noncomputable def c191trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0ff0c3f330ff3c3f30cf
noncomputable def c191trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64527) c191trrl c191trrr
noncomputable def c191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c191trl c191trr
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c191t⟩
theorem c191tlll_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tlll.values = true := by
  decide +kernel
theorem c191tllr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tllr.values = true := by
  decide +kernel
theorem c191tll_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c191tlll c191tllr (by decide +kernel) c191tlll_closed c191tllr_closed
theorem c191tlrl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tlrl.values = true := by
  decide +kernel
theorem c191tlrr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tlrr.values = true := by
  decide +kernel
theorem c191tlr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c191tlrl c191tlrr (by decide +kernel) c191tlrl_closed c191tlrr_closed
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249660) c191tll c191tlr (by decide +kernel) c191tll_closed c191tlr_closed
theorem c191trll_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trll.values = true := by
  decide +kernel
theorem c191trlr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trlr.values = true := by
  decide +kernel
theorem c191trl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c191trll c191trlr (by decide +kernel) c191trll_closed c191trlr_closed
theorem c191trrl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trrl.values = true := by
  decide +kernel
theorem c191trrr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trrr.values = true := by
  decide +kernel
theorem c191trr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64527) c191trrl c191trrr (by decide +kernel) c191trrl_closed c191trrr_closed
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c191trl c191trr (by decide +kernel) c191trl_closed c191trr_closed
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 14085299497
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x38c7164e7380003829b12000f4f589d000050d01e6000f0c40038071c594e94000080407b00038e0002c01c6381897800018000000000600f3600001803cd8000d3100000003201
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e319e29b120001e3c0798071646000038e2c7989d0004aaa000e01e2d38079800060e4eaa00026480000064382acce0000e0b5598000382000118e0e080038003992
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2642344412034) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xc4e93aaeab301e679b26c4d66799ce739c0038000), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2642344412034) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 14085315497
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4dac000ecd6d6b0003b358a92000ecd4000000320101e2000e8a549b0003b3501e4000df42d6680001803c54000d2f1496800018000000000600f1500001804d9a0000600009006f7d0
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x136b000068fb5ac0001a3e2a4800068f000e01d25180038def8d2526c0001a3c0038003892000037d24780003df4382000037be924000006438201e20001438078806f53e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939981385) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 8 3 5 0xb5ac9b5949b00f13c5515240038000), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939981385) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 14085379497
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3d590002739e8ed590002739e8000f8000039e8ab136000139e800018000739e8627f60000099001eac000034cc000000000018001eac00000180ab12f00000180af6ac000134cc
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xed58900273d590000700073d61af6ac04e73d41ab13f00013d593d58900273d593d58900003fbded58900003fbd0000000003201ab13f0000058d000f500003d3101eac04e73d41
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1732740131062273) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3d7b59ce7aeb2ed7b59ce7aeb2af6ac04e7a826ab13f00004b2e000f59ce7aeb20000700003a920000000e7ac1e0000000064382000001ce7a382000f50000060e01eac04e7a826
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xed589000007cf3d5890027ab7eed5890027ab7e3d5890000078f0000700e73aea01ebd04e73aea3d7b50027364eed7b50027364e000070007ac56af6bd04e73aea
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1052267460174) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 15154529) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x4e7300e730027300073000130000300000), (unpackWindows 12 4 5 0xab13faf6bd01ebded7b53d7b5000f5af6ac01eaced5893d5890000700000), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 3) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 3) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 3) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1732740131062273) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 3) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 3) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 3) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1052267460174) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 3) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 15154529) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 14085387497
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26a700718e0dcd4000d31149a00038e001ec000e381496800018000000000600f3500001804f540000600f3500034c4
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01c71677350e31c399a9201c71466a48003eb50000000c8040798003c29527a000f0a4f350e31c39
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953255136) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79c638daa000038e2c78f350e38726dcd438e1c9949e800050e00000190e08000463838201e600014380038003992
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a920001a3f73d8e319e29a9201e29d80038e319e201e601c551a7b98071546000e01e2d38f3d8e319e2
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2729928002986) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14883929) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x149eee7b3cf73dcc079ee6a3cd535240038000), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953255136) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2729928002986) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14883929) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 14085395497
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4dee000eed6f7b8003bb58a92000eed4000000320101e2000e8a549b8003bb501e4000df42f7680001803c54000d2f1496800018000000000600f1500001804dda0000600009006f7d0
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x137b800068fbdee0001a3e2a4800068f000e01d25180038def8d2526e0001a3c0038003892000037d24780003df4382000037be924000006438201e20001438078806f53e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939981385) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1bde01bc0018000), (unpackWindows 8 3 5 0xbdee9bdd49b80f13c5515240038000), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939981385) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 14085419497
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x149b8fafaf4526e000ebd2f5b8003af4003001c63a007c0faf8e801f0febe3a000c75f18e83cd4febd310f3500034c43cd43ebd311496800018000000000600f350000180bd5a000060007c00038e8
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f5bf5fd7d5bd6e01f5f5549bf5fd7d5adea000fad66a48003eb54dea000fad549b807d7d501e63ebf4a4f3575fd7a501e6000f4a40000003201526efebebd2f5bbfafaf43cd401f5e94079bfafd29
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254393699060) c197tll c197tlr
noncomputable def c197trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e3ac1e000e000e6480000e3ac1e000118e8e080003e31d6100000190e08079800050e000fd7c7586b7abfafedd000e01c75866a4bfafedd4dea3ebfb76b7a8fafedd4deafebfb740000e31d61
noncomputable def c197trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4debd7f6efeb7af5fdbbfadea01f6efe6a4807dbbf4dea01f6efe6a4f5fdbbf4dea0001a3c003be319ea9a920001a3c003f5fac4e01e7d7c5518003807ac4e000e38c67aab7a800068f
noncomputable def c197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32615372102) c197trl c197trr
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2655514197725) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3afe807d7c6238c7af880717f5e3ebc0018000), (unpackWindows 9 3 5 0x5eb7526f5bd537a80f33cd535240038000), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254393699060) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197trl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trl.values = true := by
  decide +kernel
theorem c197trr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trr.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32615372102) c197trl c197trr (by decide +kernel) c197trl_closed c197trr_closed
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2655514197725) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 14085427497
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe01c71654ea8003db573aa000f6d40798003c29739c000ebb000000032019a92000f6d66a70003aec01ec000e38000b00718e0755a000060000000001803cd4000060149680001803cd4000d3114e70003aec
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cea800068f9a920001a3d4ea800068f739c01edd5a6a7007b756539c01edd580038e319e201e601c55180000e38b1e3cd401edc98079800050e00000190e080004638382000e000e6480038078b4e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14883929) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x1ceaa9d501e6e7394e74d4e3cd535240038000), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14883929) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 14085435497
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe01c71654fa8003db57bea000f6d40798003c297bde000ebb000000032019a92000f6d66a78003aec01ec000e38000b00718e07d5a000060000000001803cd4000060149680001803cd4000d3114f78003aec
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef7807b7d79a9e01edf5d4f7807b7d77bea0001a3e6a4800068f53ea0001a3cf35007b7a7000e01e2d380000e38b1e01e601c5518079800050e00000190e080004638382000e000e6480038e319e2
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14883929) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x1efaa9f501e6f7bd4f7cd4f3cd535240038000), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14883929) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 15429283497
noncomputable def c200tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb00739e0ab20000e7c007b00039e03d58000d73375600035ccab20004e7818bf00009903d580001730f560000180000000006018b40000180dd58000163375600005cc
noncomputable def c200tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4e7838201ea000183aac58013c79000e01cf1640000e73c5900000190e0b7560073c413d5809cf10407a8003c310000000c806ac58003e213d5801cf1077560273c41
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698525348353) c200tll c200tlr
noncomputable def c200trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7a801364eaeea004d93aac58004f3e01eb39e36cabbace78db2aeea000d93b756007c82e01ea39e36cb756027882e000039e2c78f56027882e3d5801f20babba8e78db2
noncomputable def c200trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab16000100eac5800078f000e39ceb88f5d8e73ae2dd7639ceb880038273ae23d7609ceb88f5d8073ae2aeea01cd9380038078b56dd7601ceb8b75d8273ae2
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883816014) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939539090) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 9 3 5 0x6ebb3d775dd407aeeac3d59562c0038000), c200t⟩
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tll.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlr.values = true := by
  decide +kernel
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698525348353) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trl.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trr.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883816014) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939539090) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 15493283497
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62d000008058b7800020101ec000e782ac800139e0002c01ce78375600005cc3d58000d7318bf000099000000000600f5600001803d58000173375600035cc
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17da800038200000190e08e738000382a9ce0000e0bb538000382000e01cf1640000e73c5901ea000f0c4f560273c41dd5809cf106ac58013c79
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c201tll c201tlr
noncomputable def c201trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ac58004f3e01ea004d93b756027882e01eb39e36cabbace78db2000039e2c7aac58004ea201ea00018398be8000a92000e000ea48f56027882e
noncomputable def c201trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ac58000403ab160001e3c0038e73ae23d7639ceb8b75d8e73ae2000e09ceb88f5d8273ae201ea01cd93abba807364e000e01e2d5b75d8273ae2
noncomputable def c201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005000791630) c201trl c201trr
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82281346) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 14 3 5 0x18beeebb3d76bed6bba80f5dd587ab2ac5f6a7a9ce739c0038000), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201trl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trl.values = true := by
  decide +kernel
theorem c201trr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trr.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005000791630) c201trl c201trr (by decide +kernel) c201trl_closed c201trr_closed
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82281346) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 15557283497
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb00739e062de000080775600035cc01ec000e782ac800139e03d58000173375600005cc00000000600f56000018062f80002640f5600035cc
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62d00000e08e73800038241ce0000e096838000382000e01cf1640000e73c5901ea000f0c4f560273c41dd5809cf106ac58013c71
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7a801364eaeea004d93807ace78db2aeeb39e36caac58004e3e000039e2c78f56027882e000139e0e0807a800060e000e000ea4b756027882e
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab160001e3cf5d8e73ae2dd7639ceb8aac580004033d7609ceb8b75d8273ae2aeea01cd9380038078b56000e09ceb880038e73ae2
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883816014) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 13 3 5 0x6ebb3d775dd407aeeac3d59562d8b42d0741ce739c0038000), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883816014) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 15621283497
noncomputable def c203tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb00739e062de000080775600035cc01ec000e782ac800139e03d58000173375600005cc00000000600f56000018062f80002640f5600035cc
noncomputable def c203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe000ea480000064382000139e0e0807a800060e000e01cf1640000e73c5901ea000f0c4f560273c41dd5809cf106ac58013c71
noncomputable def c203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c203tll c203tlr
noncomputable def c203trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe01e2d5abba801364e01ea01cd93abba807364eaeeb39e36caac58004e3e3d5809e20bb756027882e01eb39e36c807a801364e
noncomputable def c203trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab160001e3d684000040362d0000100eac580004033d7639ceb8b75d8e73ae23d7609ceb8b75d8273ae2000e39ceb890840000403
noncomputable def c203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 942095074) c203trl c203trr
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15174430) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 12 3 5 0xdd767aeebba80f5dd587ab2ac5b1685a1084200038000), c203t⟩
theorem c203tll_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tll.values = true := by
  decide +kernel
theorem c203tlr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tlr.values = true := by
  decide +kernel
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c203tll c203tlr (by decide +kernel) c203tll_closed c203tlr_closed
theorem c203trl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trl.values = true := by
  decide +kernel
theorem c203trr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trr.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 942095074) c203trl c203trr (by decide +kernel) c203trl_closed c203trr_closed
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15174430) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 15749283497
noncomputable def c204tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x75cc0000cb547573000032d51d5cc000791441d73000002d51d5cc00000b541d730000844b1d5cc0002112c0000000000c0075cc0000030030b800000544075cc00079144
noncomputable def c204tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1730b00055a810000000c41c09d5cc01555a490001c00d5698400000d555a61000000003100401d70000da315cc48001555a000180035556830b3c0000100475cc01555a49
noncomputable def c204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2027224618344) c204tll c204tlr
noncomputable def c204trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1775700054c560075c00d53159775755569d325cc2c000480f801d700054c561d730055a48b9d5cc0156922e0075c0000303800070000d71200000355a607801d755569d32
noncomputable def c204trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1731100001e235cc44000079edd5dd0d55576a5cc2c0000200d730b00000f0f7577405555da800070d55576a0001c00da617800070155576a1d77405555da875dd0d55576a
noncomputable def c204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 412690526063702) c204trl c204trr
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1431734018) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0xd55405550035400150000c0000), (unpackWindows 9 3 6 0x1d5dd1d77577570075dd5cc1d731730b0001c0000), c204t⟩
theorem c204tll_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tll.values = true := by
  decide +kernel
theorem c204tlr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tlr.values = true := by
  decide +kernel
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2027224618344) c204tll c204tlr (by decide +kernel) c204tll_closed c204tlr_closed
theorem c204trl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trl.values = true := by
  decide +kernel
theorem c204trr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trr.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 412690526063702) c204trl c204trr (by decide +kernel) c204trl_closed c204trr_closed
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1431734018) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 16133283497
noncomputable def c205tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ac800139e0002c01ce780f5600035ccdd58000d73007b00039e062fc0002640f5600005cc00000000600f56000018062f8000264375600005cc
noncomputable def c205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x190e080000e73c59ab16004f1c6ac58013c793d5809cf1077560273c4162de0000804000000320101ea000f0c40038073c59
noncomputable def c205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1697720041985) c205tll c205tlr
noncomputable def c205trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7a801364eaeea004d93807ace78db2aeeb39e36caac58004f3eab160013898f56027882e01ea00018380038003a92000039e2c7b756027882e
noncomputable def c205trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab160001e3cf5d8e73ae2dd7639ceb8aac580004833d7609ceb8b75d8273ae2aeea01cd9380038078b56000e09ceb880038e73ae2
noncomputable def c205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883816014) c205trl c205trr
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82281346) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 9 3 5 0x6ebb3d775dd407aeeac3d59562c0038000), c205t⟩
theorem c205tll_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tll.values = true := by
  decide +kernel
theorem c205tlr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tlr.values = true := by
  decide +kernel
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1697720041985) c205tll c205tlr (by decide +kernel) c205tll_closed c205tlr_closed
theorem c205trl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trl.values = true := by
  decide +kernel
theorem c205trr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trr.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883816014) c205trl c205trr (by decide +kernel) c205trl_closed c205trr_closed
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82281346) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 16197283497
noncomputable def c206tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb00739e062de000080775600035cc01ec000e782ac800139e03d58000173375600005cc00000000600f56000018062f80002640f5600035cc
noncomputable def c206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62d20000e08e73800038249ce0000e096938000382000e01cf1640000e73c5901ea000f0c4f560273c41dd5809cf106ac58013c71
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c206tll c206tlr
noncomputable def c206trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7a801364eaeea004d93807ace78db2aeeb39e36caac58004e3e000039e2c78f56027882e000139e0e0807a800060e000e000ea4b756027882e
noncomputable def c206trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab160001e3cf5d8e73ae2dd7639ceb8aac580004833d7609ceb8b75d8273ae2aeea01cd9380038078b56000e09ceb880038e73ae2
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883816014) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 13 3 5 0x6ebb3d775dd407aeeac3d59562d8b4ad2749ce739c0038000), c206t⟩
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tll.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlr.values = true := by
  decide +kernel
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trl.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trr.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883816014) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 16261283497
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb00739e062de000080775600035cc01ec000e782ac800139e03d58000173375600005cc00000000600f56000018062f80002640f5600035cc
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe000ea480000064382000139e0e0807a800060e000e01cf1640000e73c5901ea000f0c4f560273c41dd5809cf106ac58013c71
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe01e2d5abba801364e01ea01cd93abba807364eaeeb39e36caac58004e3e3d5809e20bb756027882e01eb39e36c807a801364e
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab160001e3d694800048362d2000120eac580004833d7639ceb8b75d8e73ae23d7609ceb8b75d8273ae2000e39ceb892948000483
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 942095074) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15174430) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739827300e6004c0018000), (unpackWindows 12 3 5 0xdd767aeebba80f5dd587ab2ac5b1695a5294a40038000), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 942095074) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15174430) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
