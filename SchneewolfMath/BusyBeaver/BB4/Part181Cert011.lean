import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def c1546M : Machine 4 := unpackMachine4 828653437
noncomputable def c1546tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fcc00f0c03ccc0f0f030000c03030cc0c0003c
noncomputable def c1546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc337c0cd0c33700cd003c700f100334c0cd
noncomputable def c1546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c1546tll c1546tlr
noncomputable def c1546trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe30fcbc3f20c0f803f2ccf34f3cdfcf3703f2
noncomputable def c1546trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c1546trl c1546trr
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1546t⟩
theorem c1546tll_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tll.values = true := by
  decide +kernel
theorem c1546tlr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tlr.values = true := by
  decide +kernel
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c1546tll c1546tlr (by decide +kernel) c1546tll_closed c1546tlr_closed
theorem c1546trl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546trl.values = true := by
  decide +kernel
theorem c1546trr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546trr.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c1546trl c1546trr (by decide +kernel) c1546trl_closed c1546trr_closed
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 828653537
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe0ff8ffe0fc8c3e33343cd3f340fe
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 828653557
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33c4ff133373fc00c303cc3f00f1
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 828653597
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff34ccdf3c7c0df3373fc03c703c00c3030c3f0cf1
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcfcf3fff8cf30fcfcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 8508661217
noncomputable def c1550tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x34600000a01a4880000a01954838e8a885149dcc8af09549dcc8af00025dcc3e40206838e566000000000600000109606000001dce0600514838e8a88
noncomputable def c1550tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x124270b343570d80073a392069dce302d124000b34351240b0b3435000261f28252068000302d0000b030a0100027030a01002458d201d2069096302d
noncomputable def c1550tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 199169) c1550tlll c1550tllr
noncomputable def c1550tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x954a3c9790d78e038e6d1d6328013a4cd00961d150d5514a3c9790d78c49b394b520c61d194b534624a14e59124072b5e690051dcc807d78c61d194b5
noncomputable def c1550tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x4aa26455f49632a6455f49632a4c3a5454aa07455f4963287455f4929024bb7f3134624bb7f39a4f07477125a4f2647712570da4bb7f314aa24c3a545
noncomputable def c1550tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8306966687005) c1550tlrl c1550tlrr
noncomputable def c1550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10258529403981) c1550tll c1550tlr
noncomputable def c1550trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x263c94242206a1d15a620000b0b1a16000270b1a166c74000261e0015096160e0015dce160e44140000e02000058d0e020014000160e000000b1a16
noncomputable def c1550trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x78e09b35ada78e21d15ada632874792be4aa264792be632a64792be20bc38e8eae124074792be309e3c9868634624c3a29e00963c976a24aa074792be
noncomputable def c1550trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7754564724342) c1550trll c1550trlr
noncomputable def c1550trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x94bddcc8f1620c63c9772a50bc38e8f1694bc38e8f1650bddcc8f1670da4c3a2fe29024c3a2fe6cfe3c986ee80fe3c986ee34624c3a2fe00521d16b02
noncomputable def c1550trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa4f19ad62e3a4f28ad62e300024bb9c9712424bb98c7a4f24bb98c700024a12c2700028b54a530000687120334600071c17a4880071c1712428ad626b
noncomputable def c1550trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8299550963498) c1550trrl c1550trrr
noncomputable def c1550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3366781028078) c1550trl c1550trr
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3303903596034) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 2 7 0x21d17739dcc8f266471d1e4c392ec9b39285096004c38e163670b2c2c00b001c000), (unpackWindows 18 2 7 0x95494526328a40a4f1e3870d9e3120c52a800969222068d1800504900024000), c1550t⟩
theorem c1550tlll_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tlll.values = true := by
  decide +kernel
theorem c1550tllr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tllr.values = true := by
  decide +kernel
theorem c1550tll_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 199169) c1550tlll c1550tllr (by decide +kernel) c1550tlll_closed c1550tllr_closed
theorem c1550tlrl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tlrl.values = true := by
  decide +kernel
theorem c1550tlrr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tlrr.values = true := by
  decide +kernel
theorem c1550tlr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8306966687005) c1550tlrl c1550tlrr (by decide +kernel) c1550tlrl_closed c1550tlrr_closed
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10258529403981) c1550tll c1550tlr (by decide +kernel) c1550tll_closed c1550tlr_closed
theorem c1550trll_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trll.values = true := by
  decide +kernel
theorem c1550trlr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trlr.values = true := by
  decide +kernel
theorem c1550trl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7754564724342) c1550trll c1550trlr (by decide +kernel) c1550trll_closed c1550trlr_closed
theorem c1550trrl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trrl.values = true := by
  decide +kernel
theorem c1550trrr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trrr.values = true := by
  decide +kernel
theorem c1550trr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8299550963498) c1550trrl c1550trrr (by decide +kernel) c1550trrl_closed c1550trrr_closed
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3366781028078) c1550trl c1550trr (by decide +kernel) c1550trl_closed c1550trr_closed
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3303903596034) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part181
