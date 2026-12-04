import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c708M : Machine 4 := unpackMachine4 2595421397
noncomputable def c708tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1651b3a2e0b5580768b801643b3a2e005959ce8b82d563b3a2e0b55c6ce8b80164e73a2e0b55800040c2d56e73a2e00558000180000000006030d300001806d560000600b55d9ce8b8
noncomputable def c708tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaee568da2e0b5580038d82d5768da2e005946368b8aee518da2e00595a368b8aee4e8da2e0b55ba368b80164e8da2e00590e368b8aee401da2e0b558e368b8aee438da2e0b55c6368b8
noncomputable def c708tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23891241144) c708tlll c708tllr
noncomputable def c708tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdd5718c6360b55da318d8dd56e8c63637558e318d82d56e8c6360b55c6318d8dd576746363755b9d18d82d57674636375580718d80164000e360b5580718d82d56e746360b558e318d8
noncomputable def c708tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d700001a840028003b2d000001d9c5400039ce71500011b39c56b868003a9900016738a0400000032810000e738a04b55c6d18d82d563b463637558ed18d8dd571b463600000ece281
noncomputable def c708tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3802617026776) c708tlrl c708tlrr
noncomputable def c708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3802522466520) c708tll c708tlr
noncomputable def c708trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16a3b46cb405ac6d1b2d016b68c6cb405ac631b2daeeb18c6cb6bbada31b2d016ae8c6cb405a8e31b2daeea38c6cb405ab9d1b2d016a01c6cb6bba8071b2d016b6746cb6bbaba31b2d
noncomputable def c708trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb18d9d54b5dc6367552d7638d9d56b868076755000a38d9d54002ba367552d771b46b24b5d8ed1ac9000b1b46b24002d9d1ac9000a01c6b24002b9d1ac9000a3b46b24002d9ce755
noncomputable def c708trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780625831733) c708trll c708trlr
noncomputable def c708trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16a000d71805ab9ce5c62d771b3a4e8b5d8ece93a000b1b3a4e8002807693a000b673a4eb0da800058e000ae73a4eab868000302016b673b78405ac6ce76d000a00016380028ece93a
noncomputable def c708trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bbada365c6016a00230bebbac6365c6aeeae8d971805ac6365c6016b68d971805a8e365c6aeea38d971805a80765c6016a3b3971805ac6ce5c6aeea01d971805aba365c6
noncomputable def c708trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24387577286) c708trrl c708trrr
noncomputable def c708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765683541) c708trl c708trr
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3357188045613) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xb46d18d9d1b0e3600ed1b44768da318c62e8c4718d9d173a201c63670eceb39ce7380018000), (unpackWindows 8 3 5 0x2d765ae2bbae1b5016b5c340028000), c708t⟩
theorem c708tlll_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tlll.values = true := by
  decide +kernel
theorem c708tllr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tllr.values = true := by
  decide +kernel
theorem c708tll_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23891241144) c708tlll c708tllr (by decide +kernel) c708tlll_closed c708tllr_closed
theorem c708tlrl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tlrl.values = true := by
  decide +kernel
theorem c708tlrr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tlrr.values = true := by
  decide +kernel
theorem c708tlr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3802617026776) c708tlrl c708tlrr (by decide +kernel) c708tlrl_closed c708tlrr_closed
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3802522466520) c708tll c708tlr (by decide +kernel) c708tll_closed c708tlr_closed
theorem c708trll_closed : every (GhostNGram.checkLocal c708M c708S 2) c708trll.values = true := by
  decide +kernel
theorem c708trlr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708trlr.values = true := by
  decide +kernel
theorem c708trl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780625831733) c708trll c708trlr (by decide +kernel) c708trll_closed c708trlr_closed
theorem c708trrl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708trrl.values = true := by
  decide +kernel
theorem c708trrr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708trrr.values = true := by
  decide +kernel
theorem c708trr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24387577286) c708trrl c708trrr (by decide +kernel) c708trrl_closed c708trrr_closed
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765683541) c708trl c708trr (by decide +kernel) c708trl_closed c708trr_closed
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3357188045613) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 3875421397
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc4f3f1f03c7fc31003c433f1030c7c0f0fc030f030000c30030303c0fc31
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03cf0fe0c0fb303efc3fbc0020cc0830cd00c37c30dcc337f302
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 7715421397
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f3c3f8000f0cc08030d0c334303e003c7f00c030c4c0f0000c0f0300c03033f1
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 8995421397
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033cf0cfc3ff0ccc3f3000c3030f0c30f0
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf3c4ff1ffc40f1f333fcc00c4cf1
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c711tll c711tlr
noncomputable def c711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08fcdff34c02fc34ccdf03430d3c37ccd
noncomputable def c711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3fcfef0f8f3efcfbffe
noncomputable def c711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c711trl c711trr
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711trl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trl.values = true := by
  decide +kernel
theorem c711trr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trr.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c711trl c711trr (by decide +kernel) c711trl_closed c711trr_closed
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 10275421397
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fe3c03c330200c3430cd0c0f80c31003c4c0f0000c0f030fc03033f1
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 14115421397
noncomputable def c713tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033cf0cfc3ff0ccc3f3000c3030f0c30f0
noncomputable def c713tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf3c4ff1ffc40f1f333fcc00c4cf1
noncomputable def c713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c713tll c713tlr
noncomputable def c713trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08fcdff34c02fc34ccdf03430d3c37ccd
noncomputable def c713trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cffcfef0f8f3efcfbffe
noncomputable def c713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c713trl c713trr
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713tll_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tll.values = true := by
  decide +kernel
theorem c713tlr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tlr.values = true := by
  decide +kernel
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c713tll c713tlr (by decide +kernel) c713tll_closed c713tlr_closed
theorem c713trl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713trl.values = true := by
  decide +kernel
theorem c713trr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713trr.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c713trl c713trr (by decide +kernel) c713trl_closed c713trr_closed
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 15395421397
noncomputable def c714tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d5601c6360b55b9d18d82d56000e36005946368b80164e76a2e005900038d8016438da2e0b55800040c016401da2e00558000180000000006032d300001806d5600006000593a368b8
noncomputable def c714tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000ecb72da8003b2dae5a000ea640003b4e715000001d9c54b5c80006a100003b38a0400059ce2810001a738a04b55d9ce8e82d56e8c6360b55c6318d80000000ca0400046ce715
noncomputable def c714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778880358616) c714tll c714tlr
noncomputable def c714trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb18d9d54002b9da755000a38d9d54002bb51ac9ae5a01d9d54002ba36755000a3b46b24b5c8ece735000a01c6b2405aba31b2d016ae746cb405a8e31b2d016b18c6cb4002c6d1ac9
noncomputable def c714trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16ae76971805a8008caf016ae8d971805a80765c6016a38d971805ac6365c6000a01da4e8002c6ce93a000aed3a4eb2da800058eae5a0000c08002800058e000a3b3a4e805a80035c6
noncomputable def c714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24387579237) c714trl c714trr
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293874477) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x73b518d9d1b0e3600ed18c5d188e3173a201c5da746ce1d9d67380018000), (unpackWindows 6 3 5 0xb5ce5b5016b5cb40028000), c714t⟩
theorem c714tll_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tll.values = true := by
  decide +kernel
theorem c714tlr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tlr.values = true := by
  decide +kernel
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778880358616) c714tll c714tlr (by decide +kernel) c714tll_closed c714tlr_closed
theorem c714trl_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trl.values = true := by
  decide +kernel
theorem c714trr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714trr.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 2) c714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24387579237) c714trl c714trr (by decide +kernel) c714trl_closed c714trr_closed
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 2) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293874477) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 16675421397
noncomputable def c715tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2cd201bdf40b34d18f7d02cd2000df400583df47b001614661ec005800037d0016037d1ec0b34800030c016001d1ec2f3480001800000000060005480001809dd4000060005831f47b0
noncomputable def c715tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9de6000e894059806fa25000001d18540003e8c6150000cc318540028003a2500018630a04000000328100014630a04b348e8c7e02cd2c7bdf40b34bdef7d02cd2fa31f800000e8c281
noncomputable def c715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770021717968) c715tll c715tlr
noncomputable def c715trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb46619340598e8cc5d000ac7d1934b3b807464d000a37d1934002bdf464d000afa3e704002806f9c1000a3a3e704059bdefa25016637be894059b1efa252cee000e6a4002b30f9c1
noncomputable def c715trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x59d1984be0166001ae9c059b1f44be016601d12f80598df44be0166f7d12f8002b30c832000a01d20c80028e8c8329de60001238b3b800051a000afa320c805980034be
noncomputable def c715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c715trl c715trr
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24110496293) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x14661efa31f41be801d1ef7b1ef1bdf463c037b30c7d183a300018000), (unpackWindows 5 3 5 0x16779de602cc0028000), c715t⟩
theorem c715tll_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tll.values = true := by
  decide +kernel
theorem c715tlr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tlr.values = true := by
  decide +kernel
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770021717968) c715tll c715tlr (by decide +kernel) c715tll_closed c715tlr_closed
theorem c715trl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715trl.values = true := by
  decide +kernel
theorem c715trr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715trr.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c715trl c715trr (by decide +kernel) c715trl_closed c715trr_closed
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 2) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24110496293) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 21795421397
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fe3c0fc330200c3430cd0c0f80c31003c4c0f0000c0f030fc03033f1
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 99421497
noncomputable def c717tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d576732360b5580718d82d56000e36005932368b8016518da2e005900038d80164e65a2e0b55800048c016401da2e005580001800000000060169300001804e5600006000590e368b8
noncomputable def c717tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28003b2d5a72000ecb6ab48003c9900011b39c5400000767152d563b3989400059ce28100003b38a04b55c6318d82d5638c6360b55b2318d80000000ca0400032ce715
noncomputable def c717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778925840600) c717tll c717tlr
noncomputable def c717trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b236755000b18d9d54002b996755000acb46b24002c6d1ac9000a38d9d5405ac631b2d000a01c6b2405a8e31b2d016a01c6cb405ab991b2d016ac8c6cb40028ed1ac9
noncomputable def c717trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ac6365c6aad20000c0c05a8e365c6016a01d971805ab9965c6016ac8d9718002c6ce93a000a01da4e80028ece93a000a000163969c800058e000acb3a4e805a80035c6
noncomputable def c717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934671107941) c717trl c717trr
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24387570477) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x8c6cc8d871b399600ed18c59188e31732201c636732ce1d9d67300018000), (unpackWindows 6 3 5 0x169c80b52d5755a40028000), c717t⟩
theorem c717tll_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tll.values = true := by
  decide +kernel
theorem c717tlr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tlr.values = true := by
  decide +kernel
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778925840600) c717tll c717tlr (by decide +kernel) c717tll_closed c717tlr_closed
theorem c717trl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trl.values = true := by
  decide +kernel
theorem c717trr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trr.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934671107941) c717trl c717trr (by decide +kernel) c717trl_closed c717trr_closed
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 2) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24387570477) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 163421497
noncomputable def c718tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a3a789c05ee8e9e270005a0e789c0016907627017ba41d89c05ee839e2700b76800058c016801e270005680001800000000060105300001802dda00006017ba00789c0
noncomputable def c718tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2dda39ce7837768e739e0ddda01ce780b76c1d39e0dddb074e780b76c20e9e0dddb083a78377680039e05ee939e2700b7680039e00168000e780b7680739e0
noncomputable def c718tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24241473984) c718tlll c718tllr
noncomputable def c718tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4f108156ad13c420540003b1081500003c42055ab40f108156ad0ec42054000000328100018840a07776ce739e0dddae9ce780b76ce739e06ad00000a040000f10281
noncomputable def c718tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5eee01cf0d405bc1d3c35416f083b0d405b8073c35416e01cf0d405b8003c35416e000f0d4b76e21072d5a0a000ee66ed5e210da1000a000f0d405bc20ec35
noncomputable def c718tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 493589) c718tlrl c718tlrr
noncomputable def c718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787785136608) c718tll c718tlr
noncomputable def c718trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28f13bd16af63c4ef457bbce73c35016f39cf0d505bce73c35000a01cef4405bba73c35416ee9cf0d505b8e73c355eef074f0d405b8e73c355eee39cf0d57bbba73c35
noncomputable def c718trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae9e2175682ba7885d000a39e21756828e7885d6af639e2175682807885d000b0762175abdcf13bd16af6ec4ef44002cf13bd1000a01e2175682c1d885d
noncomputable def c718trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733035473) c718trll c718trlr
noncomputable def c718trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2cf10a426af73c42908002bb10a42000a3c42909abd8f10a426af6ec429096828000302000a0001a39abdce7885d000b39e2175682ce7885dbb573c421b505b800068e
noncomputable def c718trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5eef39e1b3aed58000403016ee9e1b397bbba786ce016f39e1b397bbc1d86ce016e39e1b397bb80786ce016e000db3805b80786ce016f0761b397bb8e786ce
noncomputable def c718trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671582786) c718trrl c718trrr
noncomputable def c718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1837636225117) c718trl c718trr
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1124142496821) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4e7874f039e20ec00789ce6e9cc739c1d300e73c41d880f10c42108380018000), (unpackWindows 10 3 5 0x1abdaf77416e02dcb76ddab6ad0b4140028000), c718t⟩
theorem c718tlll_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tlll.values = true := by
  decide +kernel
theorem c718tllr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tllr.values = true := by
  decide +kernel
theorem c718tll_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24241473984) c718tlll c718tllr (by decide +kernel) c718tlll_closed c718tllr_closed
theorem c718tlrl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tlrl.values = true := by
  decide +kernel
theorem c718tlrr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tlrr.values = true := by
  decide +kernel
theorem c718tlr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 493589) c718tlrl c718tlrr (by decide +kernel) c718tlrl_closed c718tlrr_closed
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787785136608) c718tll c718tlr (by decide +kernel) c718tll_closed c718tlr_closed
theorem c718trll_closed : every (GhostNGram.checkLocal c718M c718S 2) c718trll.values = true := by
  decide +kernel
theorem c718trlr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718trlr.values = true := by
  decide +kernel
theorem c718trl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733035473) c718trll c718trlr (by decide +kernel) c718trll_closed c718trlr_closed
theorem c718trrl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718trrl.values = true := by
  decide +kernel
theorem c718trrr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718trrr.values = true := by
  decide +kernel
theorem c718trr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671582786) c718trrl c718trrr (by decide +kernel) c718trrl_closed c718trrr_closed
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1837636225117) c718trl c718trr (by decide +kernel) c718trl_closed c718trr_closed
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 2) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1124142496821) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 227421497
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f1ccfc400f13f0c7fc31f03c7c0f0fc0f0f030000c30030303c00c31
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fefc00f303efcc08303e3c3fb30cdf000bc30dfcfc4030d0c3343302
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 291421497
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f10cfc733f1003c4fc31ff0c700f1c30c7f03c030c4c0f0000c0f030f03c3cc31
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f003c000fc003fc3f8303e3c3f80003ccc0b30cd0cc0bc30d00c37030d0c337f302
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 419421497
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fbf0030cc08030d0c334303e003c7f03c030c4c0f0000c0f0303c0f033f1
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 483421497
noncomputable def c722tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5599918d8016518da2e005900038d82d56033236005919968b80000000060005580001802d56000123005932368b8
noncomputable def c722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28003b2d00011b39c5400000767152d5600198940000ece2812d5718c6360000000328100016738a0400032ce715
noncomputable def c722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778918107352) c722tll c722tlr
noncomputable def c722trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c636755000b1b46b240029996755000ac8d9d540028071ac9016a6646cb405ab231b2d016b18c6cb4002b2d1ac9
noncomputable def c722trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad20000c0c05ab2365c6016b18d971805a80035c6000acb3a4e8002c6ce93a000a01da4e805a99965c6
noncomputable def c722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c722trl c722trr
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24294247213) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4636646c665803b46316462664636732ce019800180018000), (unpackWindows 4 3 5 0x16a5aac0028000), c722t⟩
theorem c722tll_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tll.values = true := by
  decide +kernel
theorem c722tlr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tlr.values = true := by
  decide +kernel
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778918107352) c722tll c722tlr (by decide +kernel) c722tll_closed c722tlr_closed
theorem c722trl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722trl.values = true := by
  decide +kernel
theorem c722trr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722trr.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c722trl c722trr (by decide +kernel) c722trl_closed c722trr_closed
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24294247213) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 547421497
noncomputable def c723tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d5768c636005966d68b80164000e360b55c6318d8aada000326005946368b80000000060005580001802d5600012300595a368b8
noncomputable def c723tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ac631b2d00016b39c540000076715000a000ecb40000ece2812d560cda360000000328100016738a0400046ce715
noncomputable def c723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778973288664) c723tll c723tlr
noncomputable def c723trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e6d6755000b6b46b24002c636755000b68d9d540028071ac9016b9b46cb405a8336b2d2d560066cd4002c6d1ac9
noncomputable def c723trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ab48000303016b18d971805ada365c6016b9b59718002807693a2d560019a98002c6ce93a000b6b3a4e805a80035c6
noncomputable def c723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c723trl c723trr
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24387984173) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x19066d9b5ad1b463600ed9b46d18c631b59d1b380018000), (unpackWindows 4 3 5 0x16a5aac0028000), c723t⟩
theorem c723tll_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tll.values = true := by
  decide +kernel
theorem c723tlr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tlr.values = true := by
  decide +kernel
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778973288664) c723tll c723tlr (by decide +kernel) c723tll_closed c723tlr_closed
theorem c723trl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723trl.values = true := by
  decide +kernel
theorem c723trr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723trr.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c723trl c723trr (by decide +kernel) c723trl_closed c723trr_closed
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24387984173) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 739421497
noncomputable def c724tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d57864636005946368b80164000e360b558f0c8d82d56000123005961968b80000000060169380001800156000060005932368b8
noncomputable def c724tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb55807862500011b39c540000076715aad2000f0740000ece2812d5718c6360000000328100016738a0400032ce715
noncomputable def c724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778918107352) c724tll c724tlr
noncomputable def c724trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b236755000acb46b24002c6d1ac9000b8659d5405ac631b2d016a3c32cb405ae191b2d016ac8c6cb40028071ac9
noncomputable def c724trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ab48000383016b865971805ab2365c6016b18d9718002807693a000a0001638002b2ce93a000b1b3a4e805a80035c6
noncomputable def c724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744712021) c724trl c724trr
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103789) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x788c6cc8db0cb00768c62c8c70c8c6ce659c3c300018000), (unpackWindows 5 3 5 0xb52d5755a40028000), c724t⟩
theorem c724tll_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tll.values = true := by
  decide +kernel
theorem c724tlr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tlr.values = true := by
  decide +kernel
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778918107352) c724tll c724tlr (by decide +kernel) c724tll_closed c724tlr_closed
theorem c724trl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724trl.values = true := by
  decide +kernel
theorem c724trr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724trr.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744712021) c724trl c724trr (by decide +kernel) c724trl_closed c724trr_closed
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103789) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 803421497
noncomputable def c725tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a3a789c0016801e270005a69d89c0016839e2700b768000180000000006012530000180015a0000600b76800058c
noncomputable def c725tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ddb39ce780b768e739e02ddae9ce780b7680739e02dda000e78005a00039e02ddb0d3a780b76e9d39e0
noncomputable def c725tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24241473984) c725tlll c725tllr
noncomputable def c725tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ab4cf108150000ec42055ab4bb1081500013c420540000f108150000000ca04000621028100003c40a05ab48f10815
noncomputable def c725tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x496f0d3b0d525b8003c35016f0d3b0d40028003c355a4a000ee66ed5e210d252ddb0869cb405b8003c35
noncomputable def c725tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 493589) c725tlrl c725tlrr
noncomputable def c725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835158995585) c725tll c725tlr
noncomputable def c725trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x125bce73c35016ee9cf0d525bba73c35016f39cf0d405b8e73c35496e01cf0d405be9d3c35496fa74f0d525b8e73c35
noncomputable def c725trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa39e2174002e9d885d5a4ba762174002807885d000a3c4ef44002bb13bd1000b3c4ef45692807885d
noncomputable def c725trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671562705) c725trll c725trlr
noncomputable def c725trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2bb10a42000a0001a3925b800068e000a3c42909692ce7885d000ae9e2175692ba7885d000b39e21756928000302
noncomputable def c725trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb56000120c05bba786ce016f39e1b3805be9d86ce000a01e290805b80036ce016e01e1b3805b8e786ce
noncomputable def c725trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753994306) c725trrl c725trrr
noncomputable def c725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551169456221) c725trl c725trr
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562318389) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x210d4e7874f039e34ec00789ce6e9cc739e9d300e73c41d880f10c4210d380018000), (unpackWindows 8 3 5 0x496e02dcb76ddab6ad2b4940028000), c725t⟩
theorem c725tlll_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tlll.values = true := by
  decide +kernel
theorem c725tllr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tllr.values = true := by
  decide +kernel
theorem c725tll_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24241473984) c725tlll c725tllr (by decide +kernel) c725tlll_closed c725tllr_closed
theorem c725tlrl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tlrl.values = true := by
  decide +kernel
theorem c725tlrr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tlrr.values = true := by
  decide +kernel
theorem c725tlr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 493589) c725tlrl c725tlrr (by decide +kernel) c725tlrl_closed c725tlrr_closed
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835158995585) c725tll c725tlr (by decide +kernel) c725tll_closed c725tlr_closed
theorem c725trll_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trll.values = true := by
  decide +kernel
theorem c725trlr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trlr.values = true := by
  decide +kernel
theorem c725trl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671562705) c725trll c725trlr (by decide +kernel) c725trll_closed c725trlr_closed
theorem c725trrl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trrl.values = true := by
  decide +kernel
theorem c725trrr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trrr.values = true := by
  decide +kernel
theorem c725trr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753994306) c725trrl c725trrr (by decide +kernel) c725trrl_closed c725trrr_closed
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551169456221) c725trl c725trr (by decide +kernel) c725trl_closed c725trr_closed
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562318389) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 867421497
noncomputable def c726tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ddb0d3a780b7680739e02dda000e78005a3a789c0016939e270005a00039e00169a762700b76800058c016801e270005680001800000000060169300001804dda000060005a0e789c0
noncomputable def c726tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000f0d569b8003c35bb563c4349400000788156ad2000ee64b76e21a72d0000ec42054000621028100003c40a04b76ce739e02dda39ce780b76ba739e00000000ca040004f10815
noncomputable def c726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787834812896) c726tll c726tlr
noncomputable def c726trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xae9e2174002ce7885d000ba762174002cf13bd16ad201e21740028e7885d000a3c4ef4405bce73c35000a01cef4405b8e73c35016e01cf0d405be9d3c35016ee9cf0d4002bb13bd1
noncomputable def c726trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5bce786cebb56000120c05b8e786ce016e01e1b3805be9d86ce016ee9e1b38002cf10a42000a01e29080028f10a42000a0001a3969b800068e000aec4290805b80036ce
noncomputable def c726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835158995714) c726trl c726trr
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24632421429) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x621a9cf0e9e073c69d800f139cdd398e73d3a601ce7883b101e210d380018000), (unpackWindows 7 3 5 0xb4dc05b96edbb56d5a40028000), c726t⟩
theorem c726tll_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tll.values = true := by
  decide +kernel
theorem c726tlr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tlr.values = true := by
  decide +kernel
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787834812896) c726tll c726tlr (by decide +kernel) c726tll_closed c726tlr_closed
theorem c726trl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726trl.values = true := by
  decide +kernel
theorem c726trr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726trr.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835158995714) c726trl c726trr (by decide +kernel) c726trl_closed c726trr_closed
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24632421429) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 931421497
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc0cc330200c3430cd0c0f80c31003c4c0f0000c0f030fc0f033f1
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 1123421497
noncomputable def c728tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb559d918d8016518da2e005900038d82d5603b23600591d968b80000000060005580001802d56000123005932368b8
noncomputable def c728tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28003b2d00011b39c5400000767152d56001d8940000ece2812d5718c6360000000328100016738a0400032ce715
noncomputable def c728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778918107352) c728tll c728tlr
noncomputable def c728trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c636755000b1b46b240029d96755000ac8d9d540028071ac9016a7646cb405ab231b2d016b18c6cb4002b2d1ac9
noncomputable def c728trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad20000e0c05ab2365c6016b18d971805a80035c6000acb3a4e8002c6ce93a000a01da4e805a9d965c6
noncomputable def c728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c728trl c728trr
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24294378285) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4636646c765803b46316462764636732ce01d8001c0018000), (unpackWindows 4 3 5 0x16a5aac0028000), c728t⟩
theorem c728tll_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tll.values = true := by
  decide +kernel
theorem c728tlr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tlr.values = true := by
  decide +kernel
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778918107352) c728tll c728tlr (by decide +kernel) c728tll_closed c728tlr_closed
theorem c728trl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728trl.values = true := by
  decide +kernel
theorem c728trr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728trr.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c728trl c728trr (by decide +kernel) c728trl_closed c728trr_closed
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24294378285) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 1187421497
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3fbf0330c0f830cd0cc08f0fe0cfc40c31003c4c0f0000c0f030fc0f0030d
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
