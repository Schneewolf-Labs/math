import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c4082M : Machine 4 := unpackMachine4 21709181217
noncomputable def c4082tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c031000c4c0313ffc03ff0cffc3fff0ccfc33cf00cfc330f0000c030f00f3c00ff0
noncomputable def c4082tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf313ccc7f3310ccc4fc31ff0c733310f0c4cc31f30c7f031cc0c4f031030c73c31
noncomputable def c4082tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c4082tlll c4082tllr
noncomputable def c4082tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300d30037c00df3fc40ff133fc4000d30fc7ff31003c73f31f3cc43f313fcc7c3f1
noncomputable def c4082tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0d0fc373f0d33c37fc0d03c37cf0dcf037cc0d0f0340c0d3c037f00d33034fc0d
noncomputable def c4082tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c4082tlrl c4082tlrr
noncomputable def c4082tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c4082tll c4082tlr
noncomputable def c4082trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30023ff37ffcd0ff34cfcdf3f373fcdf0f3403cd30f34cccd30337c0cdf33340fcd
noncomputable def c4082trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c23f30bfcc23c308ff02ffc0bf0c20fc08fc02ff0083c023c00bf002cf00b3f02
noncomputable def c4082trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c4082trll c4082trlr
noncomputable def c4082trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0330ff3b3fce0cf3b30cecf33b33ce0c038ffc2fff083fc23cf0bf3c2cff083c0e
noncomputable def c4082trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ffccfff00ffcc0ff333fcc3ff330ff3cf3300ff30f333ccc30f30f3cccf3f
noncomputable def c4082trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c4082trrl c4082trrr
noncomputable def c4082tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c4082trl c4082trr
noncomputable def c4082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c4082tl c4082tr
noncomputable def c4082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 7 3 2 0x3f3f30fc300), c4082t⟩
theorem c4082tlll_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tlll.values = true := by
  decide +kernel
theorem c4082tllr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tllr.values = true := by
  decide +kernel
theorem c4082tll_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c4082tlll c4082tllr (by decide +kernel) c4082tlll_closed c4082tllr_closed
theorem c4082tlrl_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tlrl.values = true := by
  decide +kernel
theorem c4082tlrr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tlrr.values = true := by
  decide +kernel
theorem c4082tlr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c4082tlrl c4082tlrr (by decide +kernel) c4082tlrl_closed c4082tlrr_closed
theorem c4082tl_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c4082tll c4082tlr (by decide +kernel) c4082tll_closed c4082tlr_closed
theorem c4082trll_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082trll.values = true := by
  decide +kernel
theorem c4082trlr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082trlr.values = true := by
  decide +kernel
theorem c4082trl_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c4082trll c4082trlr (by decide +kernel) c4082trll_closed c4082trlr_closed
theorem c4082trrl_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082trrl.values = true := by
  decide +kernel
theorem c4082trrr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082trrr.values = true := by
  decide +kernel
theorem c4082trr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c4082trrl c4082trrr (by decide +kernel) c4082trrl_closed c4082trrr_closed
theorem c4082tr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c4082trl c4082trr (by decide +kernel) c4082trl_closed c4082trr_closed
theorem c4082t_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c4082tl c4082tr (by decide +kernel) c4082tl_closed c4082tr_closed
noncomputable def c4082 : VerifiedNonhalting4 := ⟨c4082M,
  GhostNGram.check_neverHalts c4082M c4082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4082t_closed)⟩
noncomputable def c4083M : Machine 4 := unpackMachine4 21709341217
noncomputable def c4083tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c03cf0c33c3f0f0033c0ccf0cc3c3c0f00c3c300f0000c000f0303c0f0f0
noncomputable def c4083tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff033fc3f3f0ccfc0f3f003fc0c3f0f0fc003f03f3c3fcf0c0fc033f0
noncomputable def c4083tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c4083tllll c4083tlllr
noncomputable def c4083tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f031030c73031f00c430313c0c40031c00c4fff00ffc33ff0fffc0c031
noncomputable def c4083tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f313fcc7cf31c3cc4cf310fcc4fc31ff0c43c31330c7cc31cf0c40f31
noncomputable def c4083tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199729) c4083tllrl c4083tllrr
noncomputable def c4083tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c4083tlll c4083tllr
noncomputable def c4083tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff133fc7f3f1ccfc4f3f103fc4c3f1f0fc403f1003c700f1c0fc433f1
noncomputable def c4083tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00d03037300df0034300d3c034000dc0034fff10ffc73ff1fffc4c00d
noncomputable def c4083tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c4083tlrll c4083tlrlr
noncomputable def c4083tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f0d3fc37cf0dc3c34cf0d0fc34fc0dff0343c0d33037cc0dcf0340f0d
noncomputable def c4083tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfcd0ff370fcdfcf340fcd33f3433cdccf34c3cd00f3703cdf0f34f3cd
noncomputable def c4083tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c4083tlrrl c4083tlrrr
noncomputable def c4083tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199693) c4083tlrl c4083tlrr
noncomputable def c4083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c4083tll c4083tlr
noncomputable def c4083trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c023300bf002cc008f00203008c002f000800023ff37ffcdc00083002
noncomputable def c4083trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff0200f0b3f02f3c083f023fc080f02c3c08fc020f00b3c02ff008cf02
noncomputable def c4083trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248834) c4083trlll c4083trllr
noncomputable def c4083trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc23ff0bcfc2c3f08cfc20ff08f3c2fcf0833c230f0bc3c2ccf080fc2
noncomputable def c4083trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cce3333bf0cecc338f0ce03338c0cef033800ce0c0383c0ec033830ce
noncomputable def c4083trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262082) c4083trlrl c4083trlrr
noncomputable def c4083trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c4083trll c4083trlr
noncomputable def c4083trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ce03f3b33cef0f3833ce3cf3803cec0f38fcce0f33b3cceff338c3ce
noncomputable def c4083trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3cf3cc30f3330cccf33cc3ccffcefff383fce33f3bcfcecff38c033
noncomputable def c4083trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c4083trrll c4083trrlr
noncomputable def c4083trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03fccf3f03cff0f3ff3cff0c3f330ffc03fc00fcc03f030ffcc3f
noncomputable def c4083trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffff3ffc0fff30fffc3ffc3fffccff00fff0cfff03fc0cff333ff03ff
noncomputable def c4083trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c4083trrrl c4083trrrr
noncomputable def c4083trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c4083trrl c4083trrr
noncomputable def c4083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249038) c4083trl c4083trr
noncomputable def c4083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c4083tl c4083tr
noncomputable def c4083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4083t⟩
theorem c4083tllll_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tllll.values = true := by
  decide +kernel
theorem c4083tlllr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tlllr.values = true := by
  decide +kernel
theorem c4083tlll_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c4083tllll c4083tlllr (by decide +kernel) c4083tllll_closed c4083tlllr_closed
theorem c4083tllrl_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tllrl.values = true := by
  decide +kernel
theorem c4083tllrr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tllrr.values = true := by
  decide +kernel
theorem c4083tllr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199729) c4083tllrl c4083tllrr (by decide +kernel) c4083tllrl_closed c4083tllrr_closed
theorem c4083tll_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c4083tlll c4083tllr (by decide +kernel) c4083tlll_closed c4083tllr_closed
theorem c4083tlrll_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tlrll.values = true := by
  decide +kernel
theorem c4083tlrlr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tlrlr.values = true := by
  decide +kernel
theorem c4083tlrl_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c4083tlrll c4083tlrlr (by decide +kernel) c4083tlrll_closed c4083tlrlr_closed
theorem c4083tlrrl_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tlrrl.values = true := by
  decide +kernel
theorem c4083tlrrr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tlrrr.values = true := by
  decide +kernel
theorem c4083tlrr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c4083tlrrl c4083tlrrr (by decide +kernel) c4083tlrrl_closed c4083tlrrr_closed
theorem c4083tlr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199693) c4083tlrl c4083tlrr (by decide +kernel) c4083tlrl_closed c4083tlrr_closed
theorem c4083tl_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c4083tll c4083tlr (by decide +kernel) c4083tll_closed c4083tlr_closed
theorem c4083trlll_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trlll.values = true := by
  decide +kernel
theorem c4083trllr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trllr.values = true := by
  decide +kernel
theorem c4083trll_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248834) c4083trlll c4083trllr (by decide +kernel) c4083trlll_closed c4083trllr_closed
theorem c4083trlrl_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trlrl.values = true := by
  decide +kernel
theorem c4083trlrr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trlrr.values = true := by
  decide +kernel
theorem c4083trlr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262082) c4083trlrl c4083trlrr (by decide +kernel) c4083trlrl_closed c4083trlrr_closed
theorem c4083trl_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c4083trll c4083trlr (by decide +kernel) c4083trll_closed c4083trlr_closed
theorem c4083trrll_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trrll.values = true := by
  decide +kernel
theorem c4083trrlr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trrlr.values = true := by
  decide +kernel
theorem c4083trrl_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c4083trrll c4083trrlr (by decide +kernel) c4083trrll_closed c4083trrlr_closed
theorem c4083trrrl_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trrrl.values = true := by
  decide +kernel
theorem c4083trrrr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trrrr.values = true := by
  decide +kernel
theorem c4083trrr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c4083trrrl c4083trrrr (by decide +kernel) c4083trrrl_closed c4083trrrr_closed
theorem c4083trr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c4083trrl c4083trrr (by decide +kernel) c4083trrl_closed c4083trrr_closed
theorem c4083tr_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249038) c4083trl c4083trr (by decide +kernel) c4083trl_closed c4083trr_closed
theorem c4083t_closed : every (GhostNGram.checkLocal c4083M c4083S 2) c4083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c4083tl c4083tr (by decide +kernel) c4083tl_closed c4083tr_closed
noncomputable def c4083 : VerifiedNonhalting4 := ⟨c4083M,
  GhostNGram.check_neverHalts c4083M c4083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4083t_closed)⟩
noncomputable def c4084M : Machine 4 := unpackMachine4 21709501217
noncomputable def c4084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203c43f10f34ff000c0cf00fc0331
noncomputable def c4084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0333038cce3f38cf3
noncomputable def c4084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c4084tl c4084tr
noncomputable def c4084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4084t⟩
theorem c4084tl_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084tl.values = true := by
  decide +kernel
theorem c4084tr_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084tr.values = true := by
  decide +kernel
theorem c4084t_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c4084tl c4084tr (by decide +kernel) c4084tl_closed c4084tr_closed
noncomputable def c4084 : VerifiedNonhalting4 := ⟨c4084M,
  GhostNGram.check_neverHalts c4084M c4084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4084t_closed)⟩
noncomputable def c4085M : Machine 4 := unpackMachine4 21709981217
noncomputable def c4085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc23c08cc20f3400d0c34c0203c40310cc43f000c0cf03fc03f1
noncomputable def c4085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffccfcff3c0ff0ff33cf333c3ccfce3c38ccec0cf3f3
noncomputable def c4085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4085tl c4085tr
noncomputable def c4085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4085t⟩
theorem c4085tl_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085tl.values = true := by
  decide +kernel
theorem c4085tr_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085tr.values = true := by
  decide +kernel
theorem c4085t_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4085tl c4085tr (by decide +kernel) c4085tl_closed c4085tr_closed
noncomputable def c4085 : VerifiedNonhalting4 := ⟨c4085M,
  GhostNGram.check_neverHalts c4085M c4085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4085t_closed)⟩
noncomputable def c4086M : Machine 4 := unpackMachine4 21710141217
noncomputable def c4086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc230383f10f34cc23fc033100c0cf00fc00f1
noncomputable def c4086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff03cccf33338fcec0cc3f3
noncomputable def c4086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c4086tl c4086tr
noncomputable def c4086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4086t⟩
theorem c4086tl_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086tl.values = true := by
  decide +kernel
theorem c4086tr_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086tr.values = true := by
  decide +kernel
theorem c4086t_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c4086tl c4086tr (by decide +kernel) c4086tl_closed c4086tr_closed
noncomputable def c4086 : VerifiedNonhalting4 := ⟨c4086M,
  GhostNGram.check_neverHalts c4086M c4086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4086t_closed)⟩
noncomputable def c4087M : Machine 4 := unpackMachine4 21710301217
noncomputable def c4087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c38cc20fc43cd3f08ff00cc4cf000c00f00fc00f1
noncomputable def c4087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff33fc0fc33fc3fccf3cfcf3333f3b033c3ccff3
noncomputable def c4087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4087tl c4087tr
noncomputable def c4087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4087t⟩
theorem c4087tl_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087tl.values = true := by
  decide +kernel
theorem c4087tr_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087tr.values = true := by
  decide +kernel
theorem c4087t_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4087tl c4087tr (by decide +kernel) c4087tl_closed c4087tr_closed
noncomputable def c4087 : VerifiedNonhalting4 := ⟨c4087M,
  GhostNGram.check_neverHalts c4087M c4087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4087t_closed)⟩
noncomputable def c4088M : Machine 4 := unpackMachine4 21710781217
noncomputable def c4088tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x29638501553540000140400000000c50100001b44314047147000005010000000000c00000025b443000001496e164c1514700000501
noncomputable def c4088tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x55407163934015558e58e4d553556396393400006e164e1500002164e1404000084a58e15000016396385554d500001c25
noncomputable def c4088tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 962823425) c4088tlll c4088tllr
noncomputable def c4088tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x57163965500014e58e59545553396396554d54ce58e595554d56de58e4d005549716393554d525c58e4d00555b796393400056e129655
noncomputable def c4088tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4d54c025c59553553000716551554c025c59553553796396554d54dc58e59540005796396551554de58e5954555300071655
noncomputable def c4088tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 93816872998485) c4088tlrl c4088tlrr
noncomputable def c4088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 374748811202125) c4088tll c4088tlr
noncomputable def c4088trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x154d50007135955355c58e4d6401557963935955355e58e4d6554d5396393594d54c96de595401556e12935900554e58e4d64015571639359
noncomputable def c4088trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1496d13039354500000702000140000303954d50096de855535496de4d64015525b84a6555354000971b451c500000702
noncomputable def c4088trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 374748791378777) c4088trll c4088trlr
noncomputable def c4088trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x55536de5953a4d54c071654e8555325c5953a4d54c971654e9355358e5953a00016129654e8000558e5953a1554d639654e8555301c5953a
noncomputable def c4088trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x530025b851c00000096d1170001400096ccd35530096d57a00015b85954e93553000015724d54c000955c8014c00000903
noncomputable def c4088trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 340107419030842) c4088trrl c4088trrr
noncomputable def c4088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 93815603483946) c4088trl c4088trr
noncomputable def c4088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 93815603435093) c4088tl c4088tr
noncomputable def c4088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 6 0x25b8496de00970001c0096db8596de58971601c59639684a5896d179639c58e39639b84a000240000), (unpackWindows 10 3 6 0x5535401554d54c55535451c71474d51451c5000140000), c4088t⟩
theorem c4088tlll_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088tlll.values = true := by
  decide +kernel
theorem c4088tllr_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088tllr.values = true := by
  decide +kernel
theorem c4088tll_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 962823425) c4088tlll c4088tllr (by decide +kernel) c4088tlll_closed c4088tllr_closed
theorem c4088tlrl_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088tlrl.values = true := by
  decide +kernel
theorem c4088tlrr_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088tlrr.values = true := by
  decide +kernel
theorem c4088tlr_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 93816872998485) c4088tlrl c4088tlrr (by decide +kernel) c4088tlrl_closed c4088tlrr_closed
theorem c4088tl_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 374748811202125) c4088tll c4088tlr (by decide +kernel) c4088tll_closed c4088tlr_closed
theorem c4088trll_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088trll.values = true := by
  decide +kernel
theorem c4088trlr_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088trlr.values = true := by
  decide +kernel
theorem c4088trl_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 374748791378777) c4088trll c4088trlr (by decide +kernel) c4088trll_closed c4088trlr_closed
theorem c4088trrl_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088trrl.values = true := by
  decide +kernel
theorem c4088trrr_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088trrr.values = true := by
  decide +kernel
theorem c4088trr_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 340107419030842) c4088trrl c4088trrr (by decide +kernel) c4088trrl_closed c4088trrr_closed
theorem c4088tr_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 93815603483946) c4088trl c4088trr (by decide +kernel) c4088trl_closed c4088trr_closed
theorem c4088t_closed : every (GhostNGram.checkLocal c4088M c4088S 2) c4088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 93815603435093) c4088tl c4088tr (by decide +kernel) c4088tl_closed c4088tr_closed
noncomputable def c4088 : VerifiedNonhalting4 := ⟨c4088M,
  GhostNGram.check_neverHalts c4088M c4088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4088t_closed)⟩
noncomputable def c4089M : Machine 4 := unpackMachine4 21710941217
noncomputable def c4089tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0f3f0fcfc00ff03f3c3fcf0000c0f0f0fc3c033f0
noncomputable def c4089tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d03fc4000d0c0340f31fffc00031030c400f1
noncomputable def c4089tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c4089tlll c4089tllr
noncomputable def c4089tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0fc34ff0dffc37fc0d030343c0d3f0340f0d
noncomputable def c4089tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c320c0c8f032fc0c8ffcdfcf340fcd0ff37ffcd
noncomputable def c4089tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c4089tlrl c4089tlrr
noncomputable def c4089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c4089tll c4089tlr
noncomputable def c4089trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff23cfcbf3f20ffcbff32ff0c83f323fcc833f2
noncomputable def c4089trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ceff33833ce3cf3bf0ce0c0383c0e3c338fcce
noncomputable def c4089trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c4089trll c4089trlr
noncomputable def c4089trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3f0c3cc3cf3f00fccc333ff3bffce300cccf33
noncomputable def c4089trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff30fffc3ff33fffccff303ffc0ff333fc03ff
noncomputable def c4089trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249663) c4089trrl c4089trrr
noncomputable def c4089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c4089trl c4089trr
noncomputable def c4089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c4089tl c4089tr
noncomputable def c4089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0xfcf0c0), c4089t⟩
theorem c4089tlll_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089tlll.values = true := by
  decide +kernel
theorem c4089tllr_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089tllr.values = true := by
  decide +kernel
theorem c4089tll_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c4089tlll c4089tllr (by decide +kernel) c4089tlll_closed c4089tllr_closed
theorem c4089tlrl_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089tlrl.values = true := by
  decide +kernel
theorem c4089tlrr_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089tlrr.values = true := by
  decide +kernel
theorem c4089tlr_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c4089tlrl c4089tlrr (by decide +kernel) c4089tlrl_closed c4089tlrr_closed
theorem c4089tl_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c4089tll c4089tlr (by decide +kernel) c4089tll_closed c4089tlr_closed
theorem c4089trll_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089trll.values = true := by
  decide +kernel
theorem c4089trlr_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089trlr.values = true := by
  decide +kernel
theorem c4089trl_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c4089trll c4089trlr (by decide +kernel) c4089trll_closed c4089trlr_closed
theorem c4089trrl_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089trrl.values = true := by
  decide +kernel
theorem c4089trrr_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089trrr.values = true := by
  decide +kernel
theorem c4089trr_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249663) c4089trrl c4089trrr (by decide +kernel) c4089trrl_closed c4089trrr_closed
theorem c4089tr_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c4089trl c4089trr (by decide +kernel) c4089trl_closed c4089trr_closed
theorem c4089t_closed : every (GhostNGram.checkLocal c4089M c4089S 2) c4089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c4089tl c4089tr (by decide +kernel) c4089tl_closed c4089tr_closed
noncomputable def c4089 : VerifiedNonhalting4 := ⟨c4089M,
  GhostNGram.check_neverHalts c4089M c4089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4089t_closed)⟩
noncomputable def c4090M : Machine 4 := unpackMachine4 21711581217
noncomputable def c4090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c43f10f34ff000c0cf00fc0331
noncomputable def c4090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0333038cce3f38cf3
noncomputable def c4090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4090tl c4090tr
noncomputable def c4090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4090t⟩
theorem c4090tl_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090tl.values = true := by
  decide +kernel
theorem c4090tr_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090tr.values = true := by
  decide +kernel
theorem c4090t_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4090tl c4090tr (by decide +kernel) c4090tl_closed c4090tr_closed
noncomputable def c4090 : VerifiedNonhalting4 := ⟨c4090M,
  GhostNGram.check_neverHalts c4090M c4090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4090t_closed)⟩
noncomputable def c4091M : Machine 4 := unpackMachine4 21711741217
noncomputable def c4091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83f10f34cf23fc033100c0cf00fc00f1
noncomputable def c4091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cccf333383ce3f3b03f
noncomputable def c4091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4091tl c4091tr
noncomputable def c4091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4091t⟩
theorem c4091tl_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091tl.values = true := by
  decide +kernel
theorem c4091tr_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091tr.values = true := by
  decide +kernel
theorem c4091t_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4091tl c4091tr (by decide +kernel) c4091tl_closed c4091tr_closed
noncomputable def c4091 : VerifiedNonhalting4 := ⟨c4091M,
  GhostNGram.check_neverHalts c4091M c4091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4091t_closed)⟩
noncomputable def c4092M : Machine 4 := unpackMachine4 21711901217
noncomputable def c4092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c43f10f34ff000c0cf00fc0331
noncomputable def c4092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0333038cce3f38cf3
noncomputable def c4092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4092tl c4092tr
noncomputable def c4092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4092t⟩
theorem c4092tl_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092tl.values = true := by
  decide +kernel
theorem c4092tr_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092tr.values = true := by
  decide +kernel
theorem c4092t_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4092tl c4092tr (by decide +kernel) c4092tl_closed c4092tr_closed
noncomputable def c4092 : VerifiedNonhalting4 := ⟨c4092M,
  GhostNGram.check_neverHalts c4092M c4092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4092t_closed)⟩
noncomputable def c4093M : Machine 4 := unpackMachine4 21709029217
noncomputable def c4093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203c43f10f343f000c00f033c0ff0
noncomputable def c4093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4093tl c4093tr
noncomputable def c4093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4093t⟩
theorem c4093tl_closed : every (GhostNGram.checkLocal c4093M c4093S 1) c4093tl.values = true := by
  decide +kernel
theorem c4093tr_closed : every (GhostNGram.checkLocal c4093M c4093S 1) c4093tr.values = true := by
  decide +kernel
theorem c4093t_closed : every (GhostNGram.checkLocal c4093M c4093S 1) c4093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4093tl c4093tr (by decide +kernel) c4093tl_closed c4093tr_closed
noncomputable def c4093 : VerifiedNonhalting4 := ⟨c4093M,
  GhostNGram.check_neverHalts c4093M c4093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4093t_closed)⟩
noncomputable def c4094M : Machine 4 := unpackMachine4 21709189217
noncomputable def c4094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc083f10f34ff000c0cf00fc00f1
noncomputable def c4094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4094tl c4094tr
noncomputable def c4094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4094t⟩
theorem c4094tl_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094tl.values = true := by
  decide +kernel
theorem c4094tr_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094tr.values = true := by
  decide +kernel
theorem c4094t_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4094tl c4094tr (by decide +kernel) c4094tl_closed c4094tr_closed
noncomputable def c4094 : VerifiedNonhalting4 := ⟨c4094M,
  GhostNGram.check_neverHalts c4094M c4094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4094t_closed)⟩
noncomputable def c4095M : Machine 4 := unpackMachine4 21709349217
noncomputable def c4095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30380ce0f08302030800e0fc4ff003c4cf000c00f00fc03cd
noncomputable def c4095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff00ff03fc3fc0f333cc0330f38fcec0cc3f3
noncomputable def c4095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4095tl c4095tr
noncomputable def c4095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4095t⟩
theorem c4095tl_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tl.values = true := by
  decide +kernel
theorem c4095tr_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tr.values = true := by
  decide +kernel
theorem c4095t_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4095tl c4095tr (by decide +kernel) c4095tl_closed c4095tr_closed
noncomputable def c4095 : VerifiedNonhalting4 := ⟨c4095M,
  GhostNGram.check_neverHalts c4095M c4095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4095t_closed)⟩
noncomputable def c4096M : Machine 4 := unpackMachine4 21709509217
noncomputable def c4096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0fc43cd0c08ff000c0cf00fc00f1
noncomputable def c4096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0ffccf33f3b03303cc3f3
noncomputable def c4096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4096tl c4096tr
noncomputable def c4096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4096t⟩
theorem c4096tl_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096tl.values = true := by
  decide +kernel
theorem c4096tr_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096tr.values = true := by
  decide +kernel
theorem c4096t_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4096tl c4096tr (by decide +kernel) c4096tl_closed c4096tr_closed
noncomputable def c4096 : VerifiedNonhalting4 := ⟨c4096M,
  GhostNGram.check_neverHalts c4096M c4096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4096t_closed)⟩
noncomputable def c4097M : Machine 4 := unpackMachine4 21709829217
noncomputable def c4097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383cd0c08c0e3fc00f100c0cf00fc03f1
noncomputable def c4097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c4097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4097tl c4097tr
noncomputable def c4097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4097t⟩
theorem c4097tl_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097tl.values = true := by
  decide +kernel
theorem c4097tr_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097tr.values = true := by
  decide +kernel
theorem c4097t_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4097tl c4097tr (by decide +kernel) c4097tl_closed c4097tr_closed
noncomputable def c4097 : VerifiedNonhalting4 := ⟨c4097M,
  GhostNGram.check_neverHalts c4097M c4097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4097t_closed)⟩
noncomputable def c4098M : Machine 4 := unpackMachine4 21709989217
noncomputable def c4098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c08c0e30083cd00083020fc403103c43f000c0cf03fc000d
noncomputable def c4098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff33f3fcf03fc3ff0f333cf0333338fcecccf3f3
noncomputable def c4098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c4098tl c4098tr
noncomputable def c4098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4098t⟩
theorem c4098tl_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098tl.values = true := by
  decide +kernel
theorem c4098tr_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098tr.values = true := by
  decide +kernel
theorem c4098t_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c4098tl c4098tr (by decide +kernel) c4098tl_closed c4098tr_closed
noncomputable def c4098 : VerifiedNonhalting4 := ⟨c4098M,
  GhostNGram.check_neverHalts c4098M c4098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4098t_closed)⟩
noncomputable def c4099M : Machine 4 := unpackMachine4 21710149217
noncomputable def c4099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce000830230380f10fc43f000c0cf03fc03cd
noncomputable def c4099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c4099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4099tl c4099tr
noncomputable def c4099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4099t⟩
theorem c4099tl_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099tl.values = true := by
  decide +kernel
theorem c4099tr_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099tr.values = true := by
  decide +kernel
theorem c4099t_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4099tl c4099tr (by decide +kernel) c4099tl_closed c4099tr_closed
noncomputable def c4099 : VerifiedNonhalting4 := ⟨c4099M,
  GhostNGram.check_neverHalts c4099M c4099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4099t_closed)⟩
noncomputable def c4100M : Machine 4 := unpackMachine4 21710309217
noncomputable def c4100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce00ccf0e0c08c0e33380f10fc43f000c0cf03fc03cd
noncomputable def c4100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3fc3f3cfcf0f3cccc0f333ccff3
noncomputable def c4100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4100tl c4100tr
noncomputable def c4100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4100t⟩
theorem c4100tl_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100tl.values = true := by
  decide +kernel
theorem c4100tr_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100tr.values = true := by
  decide +kernel
theorem c4100t_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4100tl c4100tr (by decide +kernel) c4100tl_closed c4100tr_closed
noncomputable def c4100 : VerifiedNonhalting4 := ⟨c4100M,
  GhostNGram.check_neverHalts c4100M c4100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4100t_closed)⟩
noncomputable def c4101M : Machine 4 := unpackMachine4 21710629217
noncomputable def c4101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83f10f34ff000c0cf00fc00f1
noncomputable def c4101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4101tl c4101tr
noncomputable def c4101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4101t⟩
theorem c4101tl_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101tl.values = true := by
  decide +kernel
theorem c4101tr_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101tr.values = true := by
  decide +kernel
theorem c4101t_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4101tl c4101tr (by decide +kernel) c4101tl_closed c4101tr_closed
noncomputable def c4101 : VerifiedNonhalting4 := ⟨c4101M,
  GhostNGram.check_neverHalts c4101M c4101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4101t_closed)⟩
noncomputable def c4102M : Machine 4 := unpackMachine4 21710789217
noncomputable def c4102tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ff03ffc0f3f0000c0f0f00cfc00ff0
noncomputable def c4102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c380f320c0380fcd03fc43ff10cf343fcd
noncomputable def c4102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c4102tll c4102tlr
noncomputable def c4102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fffc3ff33ffc03ff303ffc0ff30ffc0ff30c3cc03f33ff3833ce3cf383fce300cfc03f
noncomputable def c4102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c4102tl c4102tr
noncomputable def c4102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4102t⟩
theorem c4102tll_closed : every (GhostNGram.checkLocal c4102M c4102S 2) c4102tll.values = true := by
  decide +kernel
theorem c4102tlr_closed : every (GhostNGram.checkLocal c4102M c4102S 2) c4102tlr.values = true := by
  decide +kernel
theorem c4102tl_closed : every (GhostNGram.checkLocal c4102M c4102S 2) c4102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c4102tll c4102tlr (by decide +kernel) c4102tll_closed c4102tlr_closed
theorem c4102tr_closed : every (GhostNGram.checkLocal c4102M c4102S 2) c4102tr.values = true := by
  decide +kernel
theorem c4102t_closed : every (GhostNGram.checkLocal c4102M c4102S 2) c4102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c4102tl c4102tr (by decide +kernel) c4102tl_closed c4102tr_closed
noncomputable def c4102 : VerifiedNonhalting4 := ⟨c4102M,
  GhostNGram.check_neverHalts c4102M c4102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4102t_closed)⟩
noncomputable def c4103M : Machine 4 := unpackMachine4 21710949217
noncomputable def c4103tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ff03ffc0f3f0000c0f0f00cfc00ff0
noncomputable def c4103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c383ff20c0380f320cf340fcd0ff3433f2
noncomputable def c4103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c4103tll c4103tlr
noncomputable def c4103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fffc3ff33ffc03ff303ffc0ff30ffc0ff30c3cc03f33ff3833ce3cf383fce300cfc03f
noncomputable def c4103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c4103tl c4103tr
noncomputable def c4103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4103t⟩
theorem c4103tll_closed : every (GhostNGram.checkLocal c4103M c4103S 2) c4103tll.values = true := by
  decide +kernel
theorem c4103tlr_closed : every (GhostNGram.checkLocal c4103M c4103S 2) c4103tlr.values = true := by
  decide +kernel
theorem c4103tl_closed : every (GhostNGram.checkLocal c4103M c4103S 2) c4103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c4103tll c4103tlr (by decide +kernel) c4103tll_closed c4103tlr_closed
theorem c4103tr_closed : every (GhostNGram.checkLocal c4103M c4103S 2) c4103tr.values = true := by
  decide +kernel
theorem c4103t_closed : every (GhostNGram.checkLocal c4103M c4103S 2) c4103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c4103tl c4103tr (by decide +kernel) c4103tl_closed c4103tr_closed
noncomputable def c4103 : VerifiedNonhalting4 := ⟨c4103M,
  GhostNGram.check_neverHalts c4103M c4103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4103t_closed)⟩
noncomputable def c4104M : Machine 4 := unpackMachine4 21711109217
noncomputable def c4104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0fc43cd0cc8ff000c0cf00fc00f1
noncomputable def c4104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcff33f3b03333cf03f
noncomputable def c4104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4104tl c4104tr
noncomputable def c4104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4104t⟩
theorem c4104tl_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104tl.values = true := by
  decide +kernel
theorem c4104tr_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104tr.values = true := by
  decide +kernel
theorem c4104t_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4104tl c4104tr (by decide +kernel) c4104tl_closed c4104tr_closed
noncomputable def c4104 : VerifiedNonhalting4 := ⟨c4104M,
  GhostNGram.check_neverHalts c4104M c4104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4104t_closed)⟩
noncomputable def c4105M : Machine 4 := unpackMachine4 21711429217
noncomputable def c4105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce0f343323038ff003c4cf000c00f00fc03f1
noncomputable def c4105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c4105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4105tl c4105tr
noncomputable def c4105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4105t⟩
theorem c4105tl_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105tl.values = true := by
  decide +kernel
theorem c4105tr_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105tr.values = true := by
  decide +kernel
theorem c4105t_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4105tl c4105tr (by decide +kernel) c4105tl_closed c4105tr_closed
noncomputable def c4105 : VerifiedNonhalting4 := ⟨c4105M,
  GhostNGram.check_neverHalts c4105M c4105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4105t_closed)⟩
noncomputable def c4106M : Machine 4 := unpackMachine4 21711589217
noncomputable def c4106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383cd0cc8c0e3fc00f100c0cf00fc03f1
noncomputable def c4106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c4106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4106tl c4106tr
noncomputable def c4106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4106t⟩
theorem c4106tl_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106tl.values = true := by
  decide +kernel
theorem c4106tr_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106tr.values = true := by
  decide +kernel
theorem c4106t_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4106tl c4106tr (by decide +kernel) c4106tl_closed c4106tr_closed
noncomputable def c4106 : VerifiedNonhalting4 := ⟨c4106M,
  GhostNGram.check_neverHalts c4106M c4106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4106t_closed)⟩
noncomputable def c4107M : Machine 4 := unpackMachine4 21711749217
noncomputable def c4107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0cc80f20fc80f10fc43f000c0cf03fc03cd
noncomputable def c4107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3fccf3cfcf3333f3b033c3ccff3
noncomputable def c4107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4107tl c4107tr
noncomputable def c4107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4107t⟩
theorem c4107tl_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107tl.values = true := by
  decide +kernel
theorem c4107tr_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107tr.values = true := by
  decide +kernel
theorem c4107t_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4107tl c4107tr (by decide +kernel) c4107tl_closed c4107tr_closed
noncomputable def c4107 : VerifiedNonhalting4 := ⟨c4107M,
  GhostNGram.check_neverHalts c4107M c4107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4107t_closed)⟩
noncomputable def c4108M : Machine 4 := unpackMachine4 21711909217
noncomputable def c4108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce0cc8c0e3c380f10fc43f000c0cf03fc03cd
noncomputable def c4108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3fc3f3cfcf0f3cccc0f333ccff3
noncomputable def c4108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4108tl c4108tr
noncomputable def c4108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4108t⟩
theorem c4108tl_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108tl.values = true := by
  decide +kernel
theorem c4108tr_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108tr.values = true := by
  decide +kernel
theorem c4108t_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4108tl c4108tr (by decide +kernel) c4108tl_closed c4108tr_closed
noncomputable def c4108 : VerifiedNonhalting4 := ⟨c4108M,
  GhostNGram.check_neverHalts c4108M c4108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4108t_closed)⟩
noncomputable def c4109M : Machine 4 := unpackMachine4 21708877217
noncomputable def c4109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3b0333038f0e33380f10fc43f000c0cf03fc03cd
noncomputable def c4109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3fc3f3cfcf0f3cccc0f333ccff3
noncomputable def c4109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c4109tl c4109tr
noncomputable def c4109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4109t⟩
theorem c4109tl_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109tl.values = true := by
  decide +kernel
theorem c4109tr_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109tr.values = true := by
  decide +kernel
theorem c4109t_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c4109tl c4109tr (by decide +kernel) c4109tl_closed c4109tr_closed
noncomputable def c4109 : VerifiedNonhalting4 := ⟨c4109M,
  GhostNGram.check_neverHalts c4109M c4109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4109t_closed)⟩
noncomputable def c4110M : Machine 4 := unpackMachine4 21708893277
noncomputable def c4110tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cccf30ccc3fc3ff0f333cf00fc30f000c00f033c33f0
noncomputable def c4110tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff700e0ff73fd3ff73f13fc70f1ff300f10fc7ff1
noncomputable def c4110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4110tll c4110tlr
noncomputable def c4110trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333cf033ff3803303cc3cecf38cce033b0cef338fce
noncomputable def c4110trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc3fc3ffcffc03fc0fcff30fcf3f3ffcc0ff
noncomputable def c4110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c4110trl c4110trr
noncomputable def c4110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4110tl c4110tr
noncomputable def c4110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4110t⟩
theorem c4110tll_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tll.values = true := by
  decide +kernel
theorem c4110tlr_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tlr.values = true := by
  decide +kernel
theorem c4110tl_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4110tll c4110tlr (by decide +kernel) c4110tll_closed c4110tlr_closed
theorem c4110trl_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110trl.values = true := by
  decide +kernel
theorem c4110trr_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110trr.values = true := by
  decide +kernel
theorem c4110tr_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c4110trl c4110trr (by decide +kernel) c4110trl_closed c4110trr_closed
theorem c4110t_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4110tl c4110tr (by decide +kernel) c4110tl_closed c4110tr_closed
noncomputable def c4110 : VerifiedNonhalting4 := ⟨c4110M,
  GhostNGram.check_neverHalts c4110M c4110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4110t_closed)⟩
noncomputable def c4111M : Machine 4 := unpackMachine4 21708893357
noncomputable def c4111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c4111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0333038cce3f38cf3
noncomputable def c4111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4111tl c4111tr
noncomputable def c4111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4111t⟩
theorem c4111tl_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111tl.values = true := by
  decide +kernel
theorem c4111tr_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111tr.values = true := by
  decide +kernel
theorem c4111t_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4111tl c4111tr (by decide +kernel) c4111tl_closed c4111tr_closed
noncomputable def c4111 : VerifiedNonhalting4 := ⟨c4111M,
  GhostNGram.check_neverHalts c4111M c4111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4111t_closed)⟩
noncomputable def c4112M : Machine 4 := unpackMachine4 21708893377
noncomputable def c4112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380f10fc43fd3fc0ccc00c0cf00fc0fcc
noncomputable def c4112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff03cccf33338fcec0cc3f3
noncomputable def c4112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c4112tl c4112tr
noncomputable def c4112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4112t⟩
theorem c4112tl_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112tl.values = true := by
  decide +kernel
theorem c4112tr_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112tr.values = true := by
  decide +kernel
theorem c4112t_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c4112tl c4112tr (by decide +kernel) c4112tl_closed c4112tr_closed
noncomputable def c4112 : VerifiedNonhalting4 := ⟨c4112M,
  GhostNGram.check_neverHalts c4112M c4112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4112t_closed)⟩
noncomputable def c4113M : Machine 4 := unpackMachine4 21708893477
noncomputable def c4113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0fc43fdfff03fc3ff00f133f0ff0ffc3cf000c0cf00fc3cfc
noncomputable def c4113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ffcf3c0fc3ffc0ccfceff38cce303bc0ef338cf3
noncomputable def c4113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4113tl c4113tr
noncomputable def c4113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4113t⟩
theorem c4113tl_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113tl.values = true := by
  decide +kernel
theorem c4113tr_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113tr.values = true := by
  decide +kernel
theorem c4113t_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4113tl c4113tr (by decide +kernel) c4113tl_closed c4113tr_closed
noncomputable def c4113 : VerifiedNonhalting4 := ⟨c4113M,
  GhostNGram.check_neverHalts c4113M c4113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4113t_closed)⟩
noncomputable def c4114M : Machine 4 := unpackMachine4 21708893577
noncomputable def c4114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380f10fc43fd3fc0cfc00c0cf00fc0ffc
noncomputable def c4114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffccf30f38fcec0cf03f
noncomputable def c4114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4114tl c4114tr
noncomputable def c4114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4114t⟩
theorem c4114tl_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114tl.values = true := by
  decide +kernel
theorem c4114tr_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114tr.values = true := by
  decide +kernel
theorem c4114t_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4114tl c4114tr (by decide +kernel) c4114tl_closed c4114tr_closed
noncomputable def c4114 : VerifiedNonhalting4 := ⟨c4114M,
  GhostNGram.check_neverHalts c4114M c4114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4114t_closed)⟩
noncomputable def c4115M : Machine 4 := unpackMachine4 21709221217
noncomputable def c4115tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c4fff0fffc0c03103fc03ff0000c033f0ccfc33ff0
noncomputable def c4115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fd0cff733fd3cff4f0fd003c40ff1fc0f7f0fd
noncomputable def c4115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c4115tll c4115tlr
noncomputable def c4115trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300effff73002fc00b3ffd33ff7cffd0fff4fffd
noncomputable def c4115trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3fff0fff30f30ff38c0330c3ccc0ff
noncomputable def c4115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c4115trl c4115trr
noncomputable def c4115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4115tl c4115tr
noncomputable def c4115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4115t⟩
theorem c4115tll_closed : every (GhostNGram.checkLocal c4115M c4115S 2) c4115tll.values = true := by
  decide +kernel
theorem c4115tlr_closed : every (GhostNGram.checkLocal c4115M c4115S 2) c4115tlr.values = true := by
  decide +kernel
theorem c4115tl_closed : every (GhostNGram.checkLocal c4115M c4115S 2) c4115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c4115tll c4115tlr (by decide +kernel) c4115tll_closed c4115tlr_closed
theorem c4115trl_closed : every (GhostNGram.checkLocal c4115M c4115S 2) c4115trl.values = true := by
  decide +kernel
theorem c4115trr_closed : every (GhostNGram.checkLocal c4115M c4115S 2) c4115trr.values = true := by
  decide +kernel
theorem c4115tr_closed : every (GhostNGram.checkLocal c4115M c4115S 2) c4115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c4115trl c4115trr (by decide +kernel) c4115trl_closed c4115trr_closed
theorem c4115t_closed : every (GhostNGram.checkLocal c4115M c4115S 2) c4115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4115tl c4115tr (by decide +kernel) c4115tl_closed c4115tr_closed
noncomputable def c4115 : VerifiedNonhalting4 := ⟨c4115M,
  GhostNGram.check_neverHalts c4115M c4115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4115t_closed)⟩
noncomputable def c4116M : Machine 4 := unpackMachine4 21709381217
noncomputable def c4116tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c400f13ffc03ff0cffc3fff0c3fc3f3f003fc333f0000c033f03cfc3cff0
noncomputable def c4116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fd03ff733fdfc3f433fd3cff7fff1fc0f7cff103fc70ff13ffc4f0fd
noncomputable def c4116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c4116tll c4116tlr
noncomputable def c4116trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cefcf38300ef000bf0020cf3bfffd0000b3ffdf3ff43ffd3fff70002
noncomputable def c4116trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffff3ffcc3ff00fff03fff0fff30f3303fcc033cff3bffce0c3cfc0ff
noncomputable def c4116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c4116trl c4116trr
noncomputable def c4116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c4116tl c4116tr
noncomputable def c4116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c4116t⟩
theorem c4116tll_closed : every (GhostNGram.checkLocal c4116M c4116S 2) c4116tll.values = true := by
  decide +kernel
theorem c4116tlr_closed : every (GhostNGram.checkLocal c4116M c4116S 2) c4116tlr.values = true := by
  decide +kernel
theorem c4116tl_closed : every (GhostNGram.checkLocal c4116M c4116S 2) c4116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c4116tll c4116tlr (by decide +kernel) c4116tll_closed c4116tlr_closed
theorem c4116trl_closed : every (GhostNGram.checkLocal c4116M c4116S 2) c4116trl.values = true := by
  decide +kernel
theorem c4116trr_closed : every (GhostNGram.checkLocal c4116M c4116S 2) c4116trr.values = true := by
  decide +kernel
theorem c4116tr_closed : every (GhostNGram.checkLocal c4116M c4116S 2) c4116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c4116trl c4116trr (by decide +kernel) c4116trl_closed c4116trr_closed
theorem c4116t_closed : every (GhostNGram.checkLocal c4116M c4116S 2) c4116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c4116tl c4116tr (by decide +kernel) c4116tl_closed c4116tr_closed
noncomputable def c4116 : VerifiedNonhalting4 := ⟨c4116M,
  GhostNGram.check_neverHalts c4116M c4116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4116t_closed)⟩
noncomputable def c4117M : Machine 4 := unpackMachine4 21710021217
noncomputable def c4117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff7f3fdfc3f7f03d3c3f433fd03fc7f031003c40ff0000c033f00ffc0f03d
noncomputable def c4117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc0ff300cc30f300ffc300e0cf3bfffd0fff4fffdfc0083fce
noncomputable def c4117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4117tl c4117tr
noncomputable def c4117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4117t⟩
theorem c4117tl_closed : every (GhostNGram.checkLocal c4117M c4117S 2) c4117tl.values = true := by
  decide +kernel
theorem c4117tr_closed : every (GhostNGram.checkLocal c4117M c4117S 2) c4117tr.values = true := by
  decide +kernel
theorem c4117t_closed : every (GhostNGram.checkLocal c4117M c4117S 2) c4117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4117tl c4117tr (by decide +kernel) c4117tl_closed c4117tr_closed
noncomputable def c4117 : VerifiedNonhalting4 := ⟨c4117M,
  GhostNGram.check_neverHalts c4117M c4117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4117t_closed)⟩
noncomputable def c4118M : Machine 4 := unpackMachine4 21710661217
noncomputable def c4118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff7f3fdfc3f7f03d3c3f433fd003c43ff0fc0c433f0000c3f03003fc00ff1
noncomputable def c4118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc0ff300cc30f300ffc300e0cf3bfffd0fff4fffdfc0c83fce
noncomputable def c4118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4118tl c4118tr
noncomputable def c4118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4118t⟩
theorem c4118tl_closed : every (GhostNGram.checkLocal c4118M c4118S 2) c4118tl.values = true := by
  decide +kernel
theorem c4118tr_closed : every (GhostNGram.checkLocal c4118M c4118S 2) c4118tr.values = true := by
  decide +kernel
theorem c4118t_closed : every (GhostNGram.checkLocal c4118M c4118S 2) c4118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4118tl c4118tr (by decide +kernel) c4118tl_closed c4118tr_closed
noncomputable def c4118 : VerifiedNonhalting4 := ⟨c4118M,
  GhostNGram.check_neverHalts c4118M c4118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4118t_closed)⟩
noncomputable def c4119M : Machine 4 := unpackMachine4 21710821217
noncomputable def c4119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fdfcff7f0fdfc0f4f0fd0cff7f031003c40ff0000c033f00ffc00ff1
noncomputable def c4119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc0ff300cc30f300ffc300e0cf3bfffd0fff4fffdfc0c83fce
noncomputable def c4119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4119tl c4119tr
noncomputable def c4119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4119t⟩
theorem c4119tl_closed : every (GhostNGram.checkLocal c4119M c4119S 2) c4119tl.values = true := by
  decide +kernel
theorem c4119tr_closed : every (GhostNGram.checkLocal c4119M c4119S 2) c4119tr.values = true := by
  decide +kernel
theorem c4119t_closed : every (GhostNGram.checkLocal c4119M c4119S 2) c4119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4119tl c4119tr (by decide +kernel) c4119tl_closed c4119tr_closed
noncomputable def c4119 : VerifiedNonhalting4 := ⟨c4119M,
  GhostNGram.check_neverHalts c4119M c4119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4119t_closed)⟩
noncomputable def c4120M : Machine 4 := unpackMachine4 21710981217
noncomputable def c4120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fdfcff7f0fdfc0f4f0fd0cff7f031003c40ff0000c033f00ffc00ff1
noncomputable def c4120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc0ff300cc30f300ffc300e0cf3bfffd0fff4fffdfc0c83fce
noncomputable def c4120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4120tl c4120tr
noncomputable def c4120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4120t⟩
theorem c4120tl_closed : every (GhostNGram.checkLocal c4120M c4120S 2) c4120tl.values = true := by
  decide +kernel
theorem c4120tr_closed : every (GhostNGram.checkLocal c4120M c4120S 2) c4120tr.values = true := by
  decide +kernel
theorem c4120t_closed : every (GhostNGram.checkLocal c4120M c4120S 2) c4120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4120tl c4120tr (by decide +kernel) c4120tl_closed c4120tr_closed
noncomputable def c4120 : VerifiedNonhalting4 := ⟨c4120M,
  GhostNGram.check_neverHalts c4120M c4120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4120t_closed)⟩
noncomputable def c4121M : Machine 4 := unpackMachine4 21711621217
noncomputable def c4121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fdfcff7f0fdfc0f4f0fd0cff7f031003c40ff0000c033f00ffc00ff1
noncomputable def c4121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc0ff300cc30f300ffc300e0cf3bfffd0fff4fffdfc0c83fce
noncomputable def c4121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4121tl c4121tr
noncomputable def c4121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4121t⟩
theorem c4121tl_closed : every (GhostNGram.checkLocal c4121M c4121S 2) c4121tl.values = true := by
  decide +kernel
theorem c4121tr_closed : every (GhostNGram.checkLocal c4121M c4121S 2) c4121tr.values = true := by
  decide +kernel
theorem c4121t_closed : every (GhostNGram.checkLocal c4121M c4121S 2) c4121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4121tl c4121tr (by decide +kernel) c4121tl_closed c4121tr_closed
noncomputable def c4121 : VerifiedNonhalting4 := ⟨c4121M,
  GhostNGram.check_neverHalts c4121M c4121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4121t_closed)⟩
noncomputable def c4122M : Machine 4 := unpackMachine4 21711781217
noncomputable def c4122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff4f3fdfcff7f0fdfc0f4f0fd0cff400f10ffc3f0310cfc000303c3c3f0f003fc00ff1
noncomputable def c4122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff00ffcc3fff00fcc0330c3ccc0ff0cf38f0cefc33bf0323fff7fffd0c0383fce
noncomputable def c4122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c4122tl c4122tr
noncomputable def c4122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4122t⟩
theorem c4122tl_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tl.values = true := by
  decide +kernel
theorem c4122tr_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122tr.values = true := by
  decide +kernel
theorem c4122t_closed : every (GhostNGram.checkLocal c4122M c4122S 2) c4122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c4122tl c4122tr (by decide +kernel) c4122tl_closed c4122tr_closed
noncomputable def c4122 : VerifiedNonhalting4 := ⟨c4122M,
  GhostNGram.check_neverHalts c4122M c4122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4122t_closed)⟩
noncomputable def c4123M : Machine 4 := unpackMachine4 21708909217
noncomputable def c4123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffccf33f3b033c0fcc0e0fc43fd3fc003033c03f003c4cce
noncomputable def c4123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4123t⟩
theorem c4123t_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123t.values = true := by
  decide +kernel
noncomputable def c4123 : VerifiedNonhalting4 := ⟨c4123M,
  GhostNGram.check_neverHalts c4123M c4123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4123t_closed)⟩
noncomputable def c4124M : Machine 4 := unpackMachine4 21708933217
noncomputable def c4124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffccf33f3b033c0fcc0e0fc43fd3fc003033c03f003c4cce
noncomputable def c4124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4124t⟩
theorem c4124t_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124t.values = true := by
  decide +kernel
noncomputable def c4124 : VerifiedNonhalting4 := ⟨c4124M,
  GhostNGram.check_neverHalts c4124M c4124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4124t_closed)⟩
noncomputable def c4125M : Machine 4 := unpackMachine4 21708941217
noncomputable def c4125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffccf33f3b033c0fcc0e0fc43fd3fc003033c03f003c4cce
noncomputable def c4125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4125t⟩
theorem c4125t_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125t.values = true := by
  decide +kernel
noncomputable def c4125 : VerifiedNonhalting4 := ⟨c4125M,
  GhostNGram.check_neverHalts c4125M c4125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4125t_closed)⟩
noncomputable def c4126M : Machine 4 := unpackMachine4 21709269217
noncomputable def c4126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20fc40fd0ff4ff000c0cf00fc00f1
noncomputable def c4126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4126tl c4126tr
noncomputable def c4126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4126t⟩
theorem c4126tl_closed : every (GhostNGram.checkLocal c4126M c4126S 1) c4126tl.values = true := by
  decide +kernel
theorem c4126tr_closed : every (GhostNGram.checkLocal c4126M c4126S 1) c4126tr.values = true := by
  decide +kernel
theorem c4126t_closed : every (GhostNGram.checkLocal c4126M c4126S 1) c4126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4126tl c4126tr (by decide +kernel) c4126tl_closed c4126tr_closed
noncomputable def c4126 : VerifiedNonhalting4 := ⟨c4126M,
  GhostNGram.check_neverHalts c4126M c4126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4126t_closed)⟩
noncomputable def c4127M : Machine 4 := unpackMachine4 21709429217
noncomputable def c4127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03383f10ff43c20fc0ff000c00f033c00f1
noncomputable def c4127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff33cc03f0f38fcec0cf03f
noncomputable def c4127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4127tl c4127tr
noncomputable def c4127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4127t⟩
theorem c4127tl_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127tl.values = true := by
  decide +kernel
theorem c4127tr_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127tr.values = true := by
  decide +kernel
theorem c4127t_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4127tl c4127tr (by decide +kernel) c4127tl_closed c4127tr_closed
noncomputable def c4127 : VerifiedNonhalting4 := ⟨c4127M,
  GhostNGram.check_neverHalts c4127M c4127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4127t_closed)⟩
noncomputable def c4128M : Machine 4 := unpackMachine4 21709589217
noncomputable def c4128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0fc43fd0f08ff000c0cf00fc00f1
noncomputable def c4128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f3b03333cc0ff
noncomputable def c4128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4128tl c4128tr
noncomputable def c4128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4128t⟩
theorem c4128tl_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tl.values = true := by
  decide +kernel
theorem c4128tr_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tr.values = true := by
  decide +kernel
theorem c4128t_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4128tl c4128tr (by decide +kernel) c4128tl_closed c4128tr_closed
noncomputable def c4128 : VerifiedNonhalting4 := ⟨c4128M,
  GhostNGram.check_neverHalts c4128M c4128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4128t_closed)⟩
noncomputable def c4129M : Machine 4 := unpackMachine4 21709909217
noncomputable def c4129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce0ff43c23038ff003c4cf000c03300fc03f1
noncomputable def c4129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c4129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4129tl c4129tr
noncomputable def c4129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4129t⟩
theorem c4129tl_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129tl.values = true := by
  decide +kernel
theorem c4129tr_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129tr.values = true := by
  decide +kernel
theorem c4129t_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4129tl c4129tr (by decide +kernel) c4129tl_closed c4129tr_closed
noncomputable def c4129 : VerifiedNonhalting4 := ⟨c4129M,
  GhostNGram.check_neverHalts c4129M c4129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4129t_closed)⟩
noncomputable def c4130M : Machine 4 := unpackMachine4 21710069217
noncomputable def c4130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f08c0e33083fd03083c20fc433103c43f000c0cf03fc033d
noncomputable def c4130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff33f3fcf03fc3ff0f333cf0333338fcecccf3f3
noncomputable def c4130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c4130tl c4130tr
noncomputable def c4130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4130t⟩
theorem c4130tl_closed : every (GhostNGram.checkLocal c4130M c4130S 1) c4130tl.values = true := by
  decide +kernel
theorem c4130tr_closed : every (GhostNGram.checkLocal c4130M c4130S 1) c4130tr.values = true := by
  decide +kernel
theorem c4130t_closed : every (GhostNGram.checkLocal c4130M c4130S 1) c4130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c4130tl c4130tr (by decide +kernel) c4130tl_closed c4130tr_closed
noncomputable def c4130 : VerifiedNonhalting4 := ⟨c4130M,
  GhostNGram.check_neverHalts c4130M c4130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4130t_closed)⟩
noncomputable def c4131M : Machine 4 := unpackMachine4 21710229217
noncomputable def c4131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e00083020f080f10fc43f000c0cf03fc03fd
noncomputable def c4131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3fccf3cfcf3333f3b033c3ccff3
noncomputable def c4131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4131tl c4131tr
noncomputable def c4131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4131t⟩
theorem c4131tl_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131tl.values = true := by
  decide +kernel
theorem c4131tr_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131tr.values = true := by
  decide +kernel
theorem c4131t_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4131tl c4131tr (by decide +kernel) c4131tl_closed c4131tr_closed
noncomputable def c4131 : VerifiedNonhalting4 := ⟨c4131M,
  GhostNGram.check_neverHalts c4131M c4131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4131t_closed)⟩
noncomputable def c4132M : Machine 4 := unpackMachine4 21710389217
noncomputable def c4132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcec0ccf0e0f08c0e33380f10fc43f000c0cf03fc03fd
noncomputable def c4132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3fc3f3cfcf0f3cccc0f333ccff3
noncomputable def c4132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c4132tl c4132tr
noncomputable def c4132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4132t⟩
theorem c4132tl_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132tl.values = true := by
  decide +kernel
theorem c4132tr_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132tr.values = true := by
  decide +kernel
theorem c4132t_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c4132tl c4132tr (by decide +kernel) c4132tl_closed c4132tr_closed
noncomputable def c4132 : VerifiedNonhalting4 := ⟨c4132M,
  GhostNGram.check_neverHalts c4132M c4132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4132t_closed)⟩
noncomputable def c4133M : Machine 4 := unpackMachine4 21710869217
noncomputable def c4133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfd0ff4ffd3fc00f100c0cf00fc03f1
noncomputable def c4133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cccf333383ce3f3b03f
noncomputable def c4133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4133tl c4133tr
noncomputable def c4133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4133t⟩
theorem c4133tl_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133tl.values = true := by
  decide +kernel
theorem c4133tr_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133tr.values = true := by
  decide +kernel
theorem c4133t_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4133tl c4133tr (by decide +kernel) c4133tl_closed c4133tr_closed
noncomputable def c4133 : VerifiedNonhalting4 := ⟨c4133M,
  GhostNGram.check_neverHalts c4133M c4133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4133t_closed)⟩
noncomputable def c4134M : Machine 4 := unpackMachine4 21711029217
noncomputable def c4134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83f10ff4ff000c0cf00fc00f1
noncomputable def c4134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4134tl c4134tr
noncomputable def c4134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4134t⟩
theorem c4134tl_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134tl.values = true := by
  decide +kernel
theorem c4134tr_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134tr.values = true := by
  decide +kernel
theorem c4134t_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4134tl c4134tr (by decide +kernel) c4134tl_closed c4134tr_closed
noncomputable def c4134 : VerifiedNonhalting4 := ⟨c4134M,
  GhostNGram.check_neverHalts c4134M c4134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4134t_closed)⟩
noncomputable def c4135M : Machine 4 := unpackMachine4 21711509217
noncomputable def c4135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83f10ff4ff000c0cf00fc00f1
noncomputable def c4135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4135tl c4135tr
noncomputable def c4135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4135t⟩
theorem c4135tl_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135tl.values = true := by
  decide +kernel
theorem c4135tr_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135tr.values = true := by
  decide +kernel
theorem c4135t_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4135tl c4135tr (by decide +kernel) c4135tl_closed c4135tr_closed
noncomputable def c4135 : VerifiedNonhalting4 := ⟨c4135M,
  GhostNGram.check_neverHalts c4135M c4135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4135t_closed)⟩
noncomputable def c4136M : Machine 4 := unpackMachine4 21711669217
noncomputable def c4136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83f10ff4ff000c0cf00fc00f1
noncomputable def c4136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4136tl c4136tr
noncomputable def c4136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4136t⟩
theorem c4136tl_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136tl.values = true := by
  decide +kernel
theorem c4136tr_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136tr.values = true := by
  decide +kernel
theorem c4136t_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4136tl c4136tr (by decide +kernel) c4136tl_closed c4136tr_closed
noncomputable def c4136 : VerifiedNonhalting4 := ⟨c4136M,
  GhostNGram.check_neverHalts c4136M c4136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4136t_closed)⟩
noncomputable def c4137M : Machine 4 := unpackMachine4 21711829217
noncomputable def c4137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83f10ff4ff000c0cf00fc00f1
noncomputable def c4137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4137tl c4137tr
noncomputable def c4137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4137t⟩
theorem c4137tl_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137tl.values = true := by
  decide +kernel
theorem c4137tr_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137tr.values = true := by
  decide +kernel
theorem c4137t_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4137tl c4137tr (by decide +kernel) c4137tl_closed c4137tr_closed
noncomputable def c4137 : VerifiedNonhalting4 := ⟨c4137M,
  GhostNGram.check_neverHalts c4137M c4137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4137t_closed)⟩
noncomputable def c4138M : Machine 4 := unpackMachine4 21711989217
noncomputable def c4138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0fc43fd0fc8ff000c0cf00fc00f1
noncomputable def c4138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33f3b03333cf03f
noncomputable def c4138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4138tl c4138tr
noncomputable def c4138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4138t⟩
theorem c4138tl_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138tl.values = true := by
  decide +kernel
theorem c4138tr_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138tr.values = true := by
  decide +kernel
theorem c4138t_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4138tl c4138tr (by decide +kernel) c4138tl_closed c4138tr_closed
noncomputable def c4138 : VerifiedNonhalting4 := ⟨c4138M,
  GhostNGram.check_neverHalts c4138M c4138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4138t_closed)⟩
noncomputable def c4139M : Machine 4 := unpackMachine4 21708957217
noncomputable def c4139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30383f10ff4ff000c0cf00fc00f1
noncomputable def c4139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33f3b03333cf03f
noncomputable def c4139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4139tl c4139tr
noncomputable def c4139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4139t⟩
theorem c4139tl_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tl.values = true := by
  decide +kernel
theorem c4139tr_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tr.values = true := by
  decide +kernel
theorem c4139t_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4139tl c4139tr (by decide +kernel) c4139tl_closed c4139tr_closed
noncomputable def c4139 : VerifiedNonhalting4 := ⟨c4139M,
  GhostNGram.check_neverHalts c4139M c4139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4139t_closed)⟩
noncomputable def c4140M : Machine 4 := unpackMachine4 22988813277
noncomputable def c4140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf10f333cc00c00ccc3300f1
noncomputable def c4140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c0ef0380ce3f37fcdffc43cdcf3400e
noncomputable def c4140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4140tll c4140tlr
noncomputable def c4140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0f333cfcf300cf0330f38fceff380f3
noncomputable def c4140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc0fc0ff3fcfff300ff0ff
noncomputable def c4140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c4140trl c4140trr
noncomputable def c4140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c4140tl c4140tr
noncomputable def c4140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4140t⟩
theorem c4140tll_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140tll.values = true := by
  decide +kernel
theorem c4140tlr_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140tlr.values = true := by
  decide +kernel
theorem c4140tl_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4140tll c4140tlr (by decide +kernel) c4140tll_closed c4140tlr_closed
theorem c4140trl_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140trl.values = true := by
  decide +kernel
theorem c4140trr_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140trr.values = true := by
  decide +kernel
theorem c4140tr_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c4140trl c4140trr (by decide +kernel) c4140trl_closed c4140trr_closed
theorem c4140t_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c4140tl c4140tr (by decide +kernel) c4140tl_closed c4140tr_closed
noncomputable def c4140 : VerifiedNonhalting4 := ⟨c4140M,
  GhostNGram.check_neverHalts c4140M c4140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4140t_closed)⟩
noncomputable def c4141M : Machine 4 := unpackMachine4 22988813477
noncomputable def c4141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ff10fc73f1ffc4cf103c70f10ff003003f30fccff3cf1
noncomputable def c4141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ffcf3c0fc3ffc0ccfceff38cce303bc0ef338cf3
noncomputable def c4141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4141tl c4141tr
noncomputable def c4141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4141t⟩
theorem c4141tl_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141tl.values = true := by
  decide +kernel
theorem c4141tr_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141tr.values = true := by
  decide +kernel
theorem c4141t_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4141tl c4141tr (by decide +kernel) c4141tl_closed c4141tr_closed
noncomputable def c4141 : VerifiedNonhalting4 := ⟨c4141M,
  GhostNGram.check_neverHalts c4141M c4141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4141t_closed)⟩
noncomputable def c4142M : Machine 4 := unpackMachine4 22988981217
noncomputable def c4142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f100c303000c70f1
noncomputable def c4142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cd3fc7ff100370cd
noncomputable def c4142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4142tll c4142tlr
noncomputable def c4142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff0fff3cf03f0fff0333f3bfce3338c02303bc0ef338cf3
noncomputable def c4142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4142tl c4142tr
noncomputable def c4142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4142t⟩
theorem c4142tll_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tll.values = true := by
  decide +kernel
theorem c4142tlr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tlr.values = true := by
  decide +kernel
theorem c4142tl_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4142tll c4142tlr (by decide +kernel) c4142tll_closed c4142tlr_closed
theorem c4142tr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tr.values = true := by
  decide +kernel
theorem c4142t_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4142tl c4142tr (by decide +kernel) c4142tl_closed c4142tr_closed
noncomputable def c4142 : VerifiedNonhalting4 := ⟨c4142M,
  GhostNGram.check_neverHalts c4142M c4142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4142t_closed)⟩
noncomputable def c4143M : Machine 4 := unpackMachine4 22990581217
noncomputable def c4143tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f100c3c3000c70f1
noncomputable def c4143tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3340cdffc400dc0370cd
noncomputable def c4143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4143tll c4143tlr
noncomputable def c4143trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce333bcce3f38c0e3f37fcd30cbc0e
noncomputable def c4143trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff33cfcf3c0fc3ff
noncomputable def c4143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4143trl c4143trr
noncomputable def c4143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4143tl c4143tr
noncomputable def c4143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4143t⟩
theorem c4143tll_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143tll.values = true := by
  decide +kernel
theorem c4143tlr_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143tlr.values = true := by
  decide +kernel
theorem c4143tl_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4143tll c4143tlr (by decide +kernel) c4143tll_closed c4143tlr_closed
theorem c4143trl_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143trl.values = true := by
  decide +kernel
theorem c4143trr_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143trr.values = true := by
  decide +kernel
theorem c4143tr_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4143trl c4143trr (by decide +kernel) c4143trl_closed c4143trr_closed
theorem c4143t_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4143tl c4143tr (by decide +kernel) c4143tl_closed c4143tr_closed
noncomputable def c4143 : VerifiedNonhalting4 := ⟨c4143M,
  GhostNGram.check_neverHalts c4143M c4143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4143t_closed)⟩
noncomputable def c4144M : Machine 4 := unpackMachine4 22988853257
noncomputable def c4144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf13c33f0c03c7f300c3333000c03303cc330c
noncomputable def c4144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34ccdf3343cdffc40cd0fc73f13fc70cd
noncomputable def c4144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4144tll c4144tlr
noncomputable def c4144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccfceff3b033fc38cce303bc0e3c3bcce
noncomputable def c4144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ffffcf03ff3cf3f33fcf33f
noncomputable def c4144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4144trl c4144trr
noncomputable def c4144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4144tl c4144tr
noncomputable def c4144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c4144t⟩
theorem c4144tll_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144tll.values = true := by
  decide +kernel
theorem c4144tlr_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144tlr.values = true := by
  decide +kernel
theorem c4144tl_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4144tll c4144tlr (by decide +kernel) c4144tll_closed c4144tlr_closed
theorem c4144trl_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144trl.values = true := by
  decide +kernel
theorem c4144trr_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144trr.values = true := by
  decide +kernel
theorem c4144tr_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4144trl c4144trr (by decide +kernel) c4144trl_closed c4144trr_closed
theorem c4144t_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4144tl c4144tr (by decide +kernel) c4144tl_closed c4144tr_closed
noncomputable def c4144 : VerifiedNonhalting4 := ⟨c4144M,
  GhostNGram.check_neverHalts c4144M c4144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4144t_closed)⟩
noncomputable def c4145M : Machine 4 := unpackMachine4 22988853457
noncomputable def c4145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4f3c00c03300cf3f3c
noncomputable def c4145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bc0e3c3bfcdffc43cd3f34c0e
noncomputable def c4145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4145tll c4145tlr
noncomputable def c4145trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c3cccf3f3cf033f338fceff3b333
noncomputable def c4145trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ffffcf03fccfc3ff
noncomputable def c4145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c4145trl c4145trr
noncomputable def c4145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4145tl c4145tr
noncomputable def c4145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4145t⟩
theorem c4145tll_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tll.values = true := by
  decide +kernel
theorem c4145tlr_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tlr.values = true := by
  decide +kernel
theorem c4145tl_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4145tll c4145tlr (by decide +kernel) c4145tll_closed c4145tlr_closed
theorem c4145trl_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145trl.values = true := by
  decide +kernel
theorem c4145trr_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145trr.values = true := by
  decide +kernel
theorem c4145tr_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c4145trl c4145trr (by decide +kernel) c4145trl_closed c4145trr_closed
theorem c4145t_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4145tl c4145tr (by decide +kernel) c4145tl_closed c4145tr_closed
noncomputable def c4145 : VerifiedNonhalting4 := ⟨c4145M,
  GhostNGram.check_neverHalts c4145M c4145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4145t_closed)⟩
noncomputable def c4146M : Machine 4 := unpackMachine4 22990621217
noncomputable def c4146tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa7bb5554002b5ef945000af7be5140003df2515000176a945400035f2515000b76be5140003e4a2810000000ca04000354a2810162d7bdf20000000018001627bb5ea0058ddaf7c80162f7bdf200001eed281
noncomputable def c4146tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2d6a001efac05a80f76d70174001f37cb5d0000c9fad740000e0c00000f7697000a001ee8c05a8007d66000a03df4d8b5a8000d66000ad7ca2a800280f9ae9000a0001038002ddaa8aa000af7ca2a80540000383
noncomputable def c4146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293513961) c4146tl c4146tr
noncomputable def c4146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x7bbdf26be4f7bdaf7ddaf3ddb76a80038000), (unpackWindows 4 3 5 0x2d6a02d40028000), c4146t⟩
theorem c4146tl_closed : every (GhostNGram.checkLocal c4146M c4146S 2) c4146tl.values = true := by
  decide +kernel
theorem c4146tr_closed : every (GhostNGram.checkLocal c4146M c4146S 2) c4146tr.values = true := by
  decide +kernel
theorem c4146t_closed : every (GhostNGram.checkLocal c4146M c4146S 2) c4146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293513961) c4146tl c4146tr (by decide +kernel) c4146tl_closed c4146tr_closed
noncomputable def c4146 : VerifiedNonhalting4 := ⟨c4146M,
  GhostNGram.check_neverHalts c4146M c4146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4146t_closed)⟩
noncomputable def c4147M : Machine 4 := unpackMachine4 22988869217
noncomputable def c4147tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x166001f1780540000383000157a985800280f5c3e2ce6000317805980179e1000a03de7840001eaf281000000006000000003281000a7abd534002800040e
noncomputable def c4147tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x170001ef5cb398007ae300187abe2ac00055f1ab3016603d5f3c00000f57972cf00002e7c00046a73830000739ce0c00054e73830000f8d4e0c0028007aa3
noncomputable def c4147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2696165720963) c4147tl c4147tr
noncomputable def c4147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3e3501eb57c4f57c6a7a9ce739c0038000), (unpackWindows 4 3 5 0x2ce602cc0028000), c4147t⟩
theorem c4147tl_closed : every (GhostNGram.checkLocal c4147M c4147S 2) c4147tl.values = true := by
  decide +kernel
theorem c4147tr_closed : every (GhostNGram.checkLocal c4147M c4147S 2) c4147tr.values = true := by
  decide +kernel
theorem c4147t_closed : every (GhostNGram.checkLocal c4147M c4147S 2) c4147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2696165720963) c4147tl c4147tr (by decide +kernel) c4147tl_closed c4147tr_closed
noncomputable def c4147 : VerifiedNonhalting4 := ⟨c4147M,
  GhostNGram.check_neverHalts c4147M c4147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4147t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c4148M : Machine 4 := unpackMachine4 22988893277
noncomputable def c4148tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf13f33fcc00c0cccf3300f1
noncomputable def c4148tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c0ef03b0ce3ff7ffdffc43fdcff700e
noncomputable def c4148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4148tll c4148tlr
noncomputable def c4148trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0f333cfcf300cf033cf38fceff380f3
noncomputable def c4148trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc0fc0ff3fcfff300ff0ff
noncomputable def c4148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c4148trl c4148trr
noncomputable def c4148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c4148tl c4148tr
noncomputable def c4148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4148t⟩
theorem c4148tll_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tll.values = true := by
  decide +kernel
theorem c4148tlr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tlr.values = true := by
  decide +kernel
theorem c4148tl_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4148tll c4148tlr (by decide +kernel) c4148tll_closed c4148tlr_closed
theorem c4148trl_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148trl.values = true := by
  decide +kernel
theorem c4148trr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148trr.values = true := by
  decide +kernel
theorem c4148tr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c4148trl c4148trr (by decide +kernel) c4148trl_closed c4148trr_closed
theorem c4148t_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c4148tl c4148tr (by decide +kernel) c4148tl_closed c4148tr_closed
noncomputable def c4148 : VerifiedNonhalting4 := ⟨c4148M,
  GhostNGram.check_neverHalts c4148M c4148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4148t_closed)⟩
noncomputable def c4149M : Machine 4 := unpackMachine4 22988893477
noncomputable def c4149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdffc43f13fc43fd33c7ffc03c7cfc00c0cfc3ff3cf1
noncomputable def c4149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0fff03fc3ff3ff33cffcec0cfccef038cce3f3bcf3
noncomputable def c4149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4149tl c4149tr
noncomputable def c4149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4149t⟩
theorem c4149tl_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149tl.values = true := by
  decide +kernel
theorem c4149tr_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149tr.values = true := by
  decide +kernel
theorem c4149t_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4149tl c4149tr (by decide +kernel) c4149tl_closed c4149tr_closed
noncomputable def c4149 : VerifiedNonhalting4 := ⟨c4149M,
  GhostNGram.check_neverHalts c4149M c4149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4149t_closed)⟩
noncomputable def c4150M : Machine 4 := unpackMachine4 22989061217
noncomputable def c4150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffd33f7ff1f0f7cfd0fc4cf1f3c7c3100c303003c4ff1
noncomputable def c4150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ffcf3c0fc3ffc0ccfceff38cce303bc0ef338cf3
noncomputable def c4150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4150tl c4150tr
noncomputable def c4150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4150t⟩
theorem c4150tl_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tl.values = true := by
  decide +kernel
theorem c4150tr_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tr.values = true := by
  decide +kernel
theorem c4150t_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4150tl c4150tr (by decide +kernel) c4150tl_closed c4150tr_closed
noncomputable def c4150 : VerifiedNonhalting4 := ⟨c4150M,
  GhostNGram.check_neverHalts c4150M c4150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4150t_closed)⟩
noncomputable def c4151M : Machine 4 := unpackMachine4 22990661217
noncomputable def c4151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffd33f7ff1f0f7cfd0fc4cf1f3c7c3100c3c3003c4ff1
noncomputable def c4151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ffcf3c0fc3ffc0ccfceff38cce303bc0ef338cf3
noncomputable def c4151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4151tl c4151tr
noncomputable def c4151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4151t⟩
theorem c4151tl_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151tl.values = true := by
  decide +kernel
theorem c4151tr_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151tr.values = true := by
  decide +kernel
theorem c4151t_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4151tl c4151tr (by decide +kernel) c4151tl_closed c4151tr_closed
noncomputable def c4151 : VerifiedNonhalting4 := ⟨c4151M,
  GhostNGram.check_neverHalts c4151M c4151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4151t_closed)⟩
noncomputable def c4152M : Machine 4 := unpackMachine4 22988949217
noncomputable def c4152tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x9ce733d5f19b1002733d5f19b104e733d5f19b1000003d5f19b1000000000018000000000032810000001eaf281000133d5f19b1
noncomputable def c4152tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5000f79e104e73000179e19ce73000179e19ce7301eaf5cd0001301eaf5cd0027301eaf5cd04e7301eaf5cd000b3000179e1
noncomputable def c4152tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21507012045) c4152tlll c4152tllr
noncomputable def c4152tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x2733d5eb64e000003d5eb64e000133d5eb64e04e7301eafc460001301eafc460027301eafc469ce7301eafc46000003d5eb6169ce7301ebb9e1000050000040e0027301ebb9e104e73000f79e19ce73000f79e10001301ebb9e104e7301ebb9e100005000f5c3e
noncomputable def c4152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2692945508833) c4152tll c4152tlr
noncomputable def c4152trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x500007aa30167800000b9f9ce7800000b9f9ce7800000383000a8000003832ce780000038300000000f579704e73000f5c6e9ce7300007c5e00273000f5c6e000b300007c5e9ce733d5eb64e0167300000c5e9ce7300000c5e04e7300007c5e9ce73000f5c6e
noncomputable def c4152trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x9ce7300007ae30167300007ae304e7300007ae304e7800007bd79ce73000f57cf000b800007bd79ce7800007bd700273000f57cf9ce78000f5dbf000b3000f57cf00278000f5dbf0026c01eaf8af04e6c01eaf8af9ce6c01eaf8af04e78000f5dbf04e73000f57cf
noncomputable def c4152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 51571783855) c4152trl c4152trr
noncomputable def c4152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 86256857822798) c4152tl c4152tr
noncomputable def c4152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xf501eaf0000700000), (unpackWindows 8 4 5 0x9ce7304e730167300273000b3000130000500000), c4152t⟩
theorem c4152tlll_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152tlll.values = true := by
  decide +kernel
theorem c4152tllr_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152tllr.values = true := by
  decide +kernel
theorem c4152tll_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21507012045) c4152tlll c4152tllr (by decide +kernel) c4152tlll_closed c4152tllr_closed
theorem c4152tlr_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152tlr.values = true := by
  decide +kernel
theorem c4152tl_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2692945508833) c4152tll c4152tlr (by decide +kernel) c4152tll_closed c4152tlr_closed
theorem c4152trl_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152trl.values = true := by
  decide +kernel
theorem c4152trr_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152trr.values = true := by
  decide +kernel
theorem c4152tr_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 51571783855) c4152trl c4152trr (by decide +kernel) c4152trl_closed c4152trr_closed
theorem c4152t_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 86256857822798) c4152tl c4152tr (by decide +kernel) c4152tl_closed c4152tr_closed
noncomputable def c4152 : VerifiedNonhalting4 := ⟨c4152M,
  GhostNGram.check_neverHalts c4152M c4152S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4152t_closed)⟩
noncomputable def c4153M : Machine 4 := unpackMachine4 24268965337
noncomputable def c4153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf330380f10f080cc00c03300f30f0e
noncomputable def c4153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4153t⟩
theorem c4153t_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153t.values = true := by
  decide +kernel
noncomputable def c4153 : VerifiedNonhalting4 := ⟨c4153M,
  GhostNGram.check_neverHalts c4153M c4153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4153t_closed)⟩
noncomputable def c4154M : Machine 4 := unpackMachine4 24269173217
noncomputable def c4154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf330383cd0f080f100c03300334f0e
noncomputable def c4154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4154t⟩
theorem c4154t_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154t.values = true := by
  decide +kernel
noncomputable def c4154 : VerifiedNonhalting4 := ⟨c4154M,
  GhostNGram.check_neverHalts c4154M c4154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4154t_closed)⟩
noncomputable def c4155M : Machine 4 := unpackMachine4 24269253217
noncomputable def c4155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff703d03f70fd3fc00f100c0cf00fc03f1
noncomputable def c4155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccf3c0ff0ff3338fce0f08fc2303b033
noncomputable def c4155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c4155tl c4155tr
noncomputable def c4155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4155t⟩
theorem c4155tl_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155tl.values = true := by
  decide +kernel
theorem c4155tr_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155tr.values = true := by
  decide +kernel
theorem c4155t_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c4155tl c4155tr (by decide +kernel) c4155tl_closed c4155tr_closed
noncomputable def c4155 : VerifiedNonhalting4 := ⟨c4155M,
  GhostNGram.check_neverHalts c4155M c4155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4155t_closed)⟩
noncomputable def c4156M : Machine 4 := unpackMachine4 24269765217
noncomputable def c4156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30ffccf3cccf0f3cfccc0e3c380f100c03300f0b033
noncomputable def c4156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4156t⟩
theorem c4156t_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156t.values = true := by
  decide +kernel
noncomputable def c4156 : VerifiedNonhalting4 := ⟨c4156M,
  GhostNGram.check_neverHalts c4156M c4156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4156t_closed)⟩
noncomputable def c4157M : Machine 4 := unpackMachine4 24269973217
noncomputable def c4157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff3f33fcf0f3c0cf33333ccc0e0f08fc20c340300cc40f13308f0e
noncomputable def c4157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4157t⟩
theorem c4157t_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157t.values = true := by
  decide +kernel
noncomputable def c4157 : VerifiedNonhalting4 := ⟨c4157M,
  GhostNGram.check_neverHalts c4157M c4157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4157t_closed)⟩
noncomputable def c4158M : Machine 4 := unpackMachine4 24270053217
noncomputable def c4158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce0f08fc230383f10cf433100c00f003c4cc2
noncomputable def c4158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c4158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4158tl c4158tr
noncomputable def c4158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4158t⟩
theorem c4158tl_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158tl.values = true := by
  decide +kernel
theorem c4158tr_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158tr.values = true := by
  decide +kernel
theorem c4158t_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4158tl c4158tr (by decide +kernel) c4158tl_closed c4158tr_closed
noncomputable def c4158 : VerifiedNonhalting4 := ⟨c4158M,
  GhostNGram.check_neverHalts c4158M c4158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4158t_closed)⟩
noncomputable def c4159M : Machine 4 := unpackMachine4 24270565337
noncomputable def c4159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf330380f10fc8ccc00c030c3f30f0e
noncomputable def c4159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4159t⟩
theorem c4159t_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159t.values = true := by
  decide +kernel
noncomputable def c4159 : VerifiedNonhalting4 := ⟨c4159M,
  GhostNGram.check_neverHalts c4159M c4159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4159t_closed)⟩
noncomputable def c4160M : Machine 4 := unpackMachine4 24270565537
noncomputable def c4160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133c8ffcfff00f133f3cfc00c03f0f0f03fc
noncomputable def c4160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff3f3b0333fc8c0e3338cf3
noncomputable def c4160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4160tl c4160tr
noncomputable def c4160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4160t⟩
theorem c4160tl_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tl.values = true := by
  decide +kernel
theorem c4160tr_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tr.values = true := by
  decide +kernel
theorem c4160t_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4160tl c4160tr (by decide +kernel) c4160tl_closed c4160tr_closed
noncomputable def c4160 : VerifiedNonhalting4 := ⟨c4160M,
  GhostNGram.check_neverHalts c4160M c4160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4160t_closed)⟩
noncomputable def c4161M : Machine 4 := unpackMachine4 24271365237
noncomputable def c4161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f133c80cc00c03f000303cc
noncomputable def c4161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0333038cce3f38cf3
noncomputable def c4161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4161tl c4161tr
noncomputable def c4161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4161t⟩
theorem c4161tl_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161tl.values = true := by
  decide +kernel
theorem c4161tr_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161tr.values = true := by
  decide +kernel
theorem c4161t_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4161tl c4161tr (by decide +kernel) c4161tl_closed c4161tr_closed
noncomputable def c4161 : VerifiedNonhalting4 := ⟨c4161M,
  GhostNGram.check_neverHalts c4161M c4161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4161t_closed)⟩
noncomputable def c4162M : Machine 4 := unpackMachine4 24271365277
noncomputable def c4162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0338cf20fc8ff203c43f100c03f00f300f2
noncomputable def c4162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff33cc03f0f38fcec0cf03f
noncomputable def c4162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4162tl c4162tr
noncomputable def c4162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4162t⟩
theorem c4162tl_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162tl.values = true := by
  decide +kernel
theorem c4162tr_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162tr.values = true := by
  decide +kernel
theorem c4162t_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4162tl c4162tr (by decide +kernel) c4162tl_closed c4162tr_closed
noncomputable def c4162 : VerifiedNonhalting4 := ⟨c4162M,
  GhostNGram.check_neverHalts c4162M c4162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4162t_closed)⟩
noncomputable def c4163M : Machine 4 := unpackMachine4 24271365297
noncomputable def c4163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e33c83f23fc80f100c03f00f303f1
noncomputable def c4163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f3b03333cc0ff
noncomputable def c4163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4163tl c4163tr
noncomputable def c4163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4163t⟩
theorem c4163tl_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163tl.values = true := by
  decide +kernel
theorem c4163tr_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163tr.values = true := by
  decide +kernel
theorem c4163t_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4163tl c4163tr (by decide +kernel) c4163tl_closed c4163tr_closed
noncomputable def c4163 : VerifiedNonhalting4 := ⟨c4163M,
  GhostNGram.check_neverHalts c4163M c4163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4163t_closed)⟩
noncomputable def c4164M : Machine 4 := unpackMachine4 24271365337
noncomputable def c4164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce0fc8ff230380f10fc43f000c03300f30cf2
noncomputable def c4164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c4164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4164tl c4164tr
noncomputable def c4164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4164t⟩
theorem c4164tl_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tl.values = true := by
  decide +kernel
theorem c4164tr_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tr.values = true := by
  decide +kernel
theorem c4164t_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4164tl c4164tr (by decide +kernel) c4164tl_closed c4164tr_closed
noncomputable def c4164 : VerifiedNonhalting4 := ⟨c4164M,
  GhostNGram.check_neverHalts c4164M c4164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4164t_closed)⟩
noncomputable def c4165M : Machine 4 := unpackMachine4 24271365357
noncomputable def c4165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20fc4cf20fc833100c03f00f300f1
noncomputable def c4165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4165tl c4165tr
noncomputable def c4165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4165t⟩
theorem c4165tl_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165tl.values = true := by
  decide +kernel
theorem c4165tr_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165tr.values = true := by
  decide +kernel
theorem c4165t_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4165tl c4165tr (by decide +kernel) c4165tl_closed c4165tr_closed
noncomputable def c4165 : VerifiedNonhalting4 := ⟨c4165M,
  GhostNGram.check_neverHalts c4165M c4165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4165t_closed)⟩
noncomputable def c4166M : Machine 4 := unpackMachine4 24271365377
noncomputable def c4166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e33c83f23fc80f10fc43f000c00f00f30332
noncomputable def c4166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3fccf3cfcf3333f3b033c3ccff3
noncomputable def c4166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4166tl c4166tr
noncomputable def c4166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4166t⟩
theorem c4166tl_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166tl.values = true := by
  decide +kernel
theorem c4166tr_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166tr.values = true := by
  decide +kernel
theorem c4166t_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4166tl c4166tr (by decide +kernel) c4166tl_closed c4166tr_closed
noncomputable def c4166 : VerifiedNonhalting4 := ⟨c4166M,
  GhostNGram.check_neverHalts c4166M c4166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4166t_closed)⟩
noncomputable def c4167M : Machine 4 := unpackMachine4 24271365397
noncomputable def c4167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcec0ccf0e3fc8c0e33383f133c83cc00c03f003c43f2
noncomputable def c4167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3fc3f3cfcf0f3cccc0f333ccff3
noncomputable def c4167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c4167tl c4167tr
noncomputable def c4167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4167t⟩
theorem c4167tl_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167tl.values = true := by
  decide +kernel
theorem c4167tr_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167tr.values = true := by
  decide +kernel
theorem c4167t_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c4167tl c4167tr (by decide +kernel) c4167tl_closed c4167tr_closed
noncomputable def c4167 : VerifiedNonhalting4 := ⟨c4167M,
  GhostNGram.check_neverHalts c4167M c4167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4167t_closed)⟩
noncomputable def c4168M : Machine 4 := unpackMachine4 24271365477
noncomputable def c4168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc80f100c03f00ff03f1
noncomputable def c4168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4168tl c4168tr
noncomputable def c4168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4168t⟩
theorem c4168tl_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168tl.values = true := by
  decide +kernel
theorem c4168tr_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168tr.values = true := by
  decide +kernel
theorem c4168t_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4168tl c4168tr (by decide +kernel) c4168tl_closed c4168tr_closed
noncomputable def c4168 : VerifiedNonhalting4 := ⟨c4168M,
  GhostNGram.check_neverHalts c4168M c4168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4168t_closed)⟩
noncomputable def c4169M : Machine 4 := unpackMachine4 24271365497
noncomputable def c4169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33383f23fc8c0e03c43f100c03f00ff0cf2
noncomputable def c4169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccff0fff3ffc0fc0ff3f3b03333cf0ff
noncomputable def c4169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c4169tl c4169tr
noncomputable def c4169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4169t⟩
theorem c4169tl_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tl.values = true := by
  decide +kernel
theorem c4169tr_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tr.values = true := by
  decide +kernel
theorem c4169t_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c4169tl c4169tr (by decide +kernel) c4169tl_closed c4169tr_closed
noncomputable def c4169 : VerifiedNonhalting4 := ⟨c4169M,
  GhostNGram.check_neverHalts c4169M c4169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4169t_closed)⟩
noncomputable def c4170M : Machine 4 := unpackMachine4 24271365537
noncomputable def c4170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc80f100c03f00ff03f1
noncomputable def c4170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4170tl c4170tr
noncomputable def c4170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4170t⟩
theorem c4170tl_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170tl.values = true := by
  decide +kernel
theorem c4170tr_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170tr.values = true := by
  decide +kernel
theorem c4170t_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4170tl c4170tr (by decide +kernel) c4170tl_closed c4170tr_closed
noncomputable def c4170 : VerifiedNonhalting4 := ⟨c4170M,
  GhostNGram.check_neverHalts c4170M c4170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4170t_closed)⟩
noncomputable def c4171M : Machine 4 := unpackMachine4 24271365557
noncomputable def c4171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc80f100c03f00ff03f1
noncomputable def c4171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4171tl c4171tr
noncomputable def c4171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4171t⟩
theorem c4171tl_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171tl.values = true := by
  decide +kernel
theorem c4171tr_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171tr.values = true := by
  decide +kernel
theorem c4171t_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4171tl c4171tr (by decide +kernel) c4171tl_closed c4171tr_closed
noncomputable def c4171 : VerifiedNonhalting4 := ⟨c4171M,
  GhostNGram.check_neverHalts c4171M c4171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4171t_closed)⟩
noncomputable def c4172M : Machine 4 := unpackMachine4 24271365577
noncomputable def c4172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc80f100c03f00ff03f1
noncomputable def c4172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4172tl c4172tr
noncomputable def c4172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4172t⟩
theorem c4172tl_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tl.values = true := by
  decide +kernel
theorem c4172tr_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tr.values = true := by
  decide +kernel
theorem c4172t_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4172tl c4172tr (by decide +kernel) c4172tl_closed c4172tr_closed
noncomputable def c4172 : VerifiedNonhalting4 := ⟨c4172M,
  GhostNGram.check_neverHalts c4172M c4172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4172t_closed)⟩
noncomputable def c4173M : Machine 4 := unpackMachine4 24271365597
noncomputable def c4173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e33c83f23fc80f100c03f00ff03f1
noncomputable def c4173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33f3b03333cf03f
noncomputable def c4173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4173tl c4173tr
noncomputable def c4173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4173t⟩
theorem c4173tl_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173tl.values = true := by
  decide +kernel
theorem c4173tr_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173tr.values = true := by
  decide +kernel
theorem c4173t_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4173tl c4173tr (by decide +kernel) c4173tl_closed c4173tr_closed
noncomputable def c4173 : VerifiedNonhalting4 := ⟨c4173M,
  GhostNGram.check_neverHalts c4173M c4173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4173t_closed)⟩
noncomputable def c4174M : Machine 4 := unpackMachine4 24271573217
noncomputable def c4174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383f23fc8c0e0fc43cd00c033003c4cf2
noncomputable def c4174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c4174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4174tl c4174tr
noncomputable def c4174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4174t⟩
theorem c4174tl_closed : every (GhostNGram.checkLocal c4174M c4174S 1) c4174tl.values = true := by
  decide +kernel
theorem c4174tr_closed : every (GhostNGram.checkLocal c4174M c4174S 1) c4174tr.values = true := by
  decide +kernel
theorem c4174t_closed : every (GhostNGram.checkLocal c4174M c4174S 1) c4174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4174tl c4174tr (by decide +kernel) c4174tl_closed c4174tr_closed
noncomputable def c4174 : VerifiedNonhalting4 := ⟨c4174M,
  GhostNGram.check_neverHalts c4174M c4174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4174t_closed)⟩
noncomputable def c4175M : Machine 4 := unpackMachine4 24271653217
noncomputable def c4175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc83f100c03f003c43fd
noncomputable def c4175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4175tl c4175tr
noncomputable def c4175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4175t⟩
theorem c4175tl_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tl.values = true := by
  decide +kernel
theorem c4175tr_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tr.values = true := by
  decide +kernel
theorem c4175t_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4175tl c4175tr (by decide +kernel) c4175tl_closed c4175tr_closed
noncomputable def c4175 : VerifiedNonhalting4 := ⟨c4175M,
  GhostNGram.check_neverHalts c4175M c4175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4175t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
