import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c3160M : Machine 4 := unpackMachine4 1292316677
noncomputable def c3160tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f030fccc3f0f0fc3c3c3f0f0000c0c0f0f03c0303c
noncomputable def c3160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f10cfc733f13cfc400f1c0ff0c3fcf0ff300f1
noncomputable def c3160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c3160tll c3160tlr
noncomputable def c3160trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e3c0c8c00e3c03b0032ccff4f3fdfcff7c032
noncomputable def c3160trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcfcc3380fcfc3f3fcfcf
noncomputable def c3160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c3160trl c3160trr
noncomputable def c3160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3160tl c3160tr
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3160t⟩
theorem c3160tll_closed : every (GhostNGram.checkLocal c3160M c3160S 2) c3160tll.values = true := by
  decide +kernel
theorem c3160tlr_closed : every (GhostNGram.checkLocal c3160M c3160S 2) c3160tlr.values = true := by
  decide +kernel
theorem c3160tl_closed : every (GhostNGram.checkLocal c3160M c3160S 2) c3160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c3160tll c3160tlr (by decide +kernel) c3160tll_closed c3160tlr_closed
theorem c3160trl_closed : every (GhostNGram.checkLocal c3160M c3160S 2) c3160trl.values = true := by
  decide +kernel
theorem c3160trr_closed : every (GhostNGram.checkLocal c3160M c3160S 2) c3160trr.values = true := by
  decide +kernel
theorem c3160tr_closed : every (GhostNGram.checkLocal c3160M c3160S 2) c3160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c3160trl c3160trr (by decide +kernel) c3160trl_closed c3160trr_closed
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 2) c3160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3160tl c3160tr (by decide +kernel) c3160tl_closed c3160tr_closed
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 3852316677
noncomputable def c3161t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c00ce00f38000ef00c8f0323c03833fd003c403f10c0f00030003c0f0f00c3f00032
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3161t⟩
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 2) c3161t.values = true := by
  decide +kernel
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 7692316677
noncomputable def c3162tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xada5df0bc8000b77eda90adcddfb6a4cb7377eda90002ddf048c000000006000005df0180000a000123000280076a4
noncomputable def c3162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x292c80f77a5cb7377c137000000032810000f80ca0692c80074dc9652001ef429250007bd0015a001ef40adcddf04dc
noncomputable def c3162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3494591269832) c3162tll c3162tlr
noncomputable def c3162trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29250000a1e92a80000e08ada0000382965200028780548000382000a03dded4056be17cd16e5af85f34729a0000382
noncomputable def c3162trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b491eef867015a7bbe9b9b969eefa6e00007bbe05db949eefdc22b6803de4fb2da00f793e01527bbf709b49000755e
noncomputable def c3162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23219669534) c3162trl c3162trr
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1875022675113) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf7bbe07bbc0038000), (unpackWindows 12 3 5 0xa4b396e4adce5b42b68da49b9680ada4952ca40028000), c3162t⟩
theorem c3162tll_closed : every (GhostNGram.checkLocal c3162M c3162S 2) c3162tll.values = true := by
  decide +kernel
theorem c3162tlr_closed : every (GhostNGram.checkLocal c3162M c3162S 2) c3162tlr.values = true := by
  decide +kernel
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 2) c3162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3494591269832) c3162tll c3162tlr (by decide +kernel) c3162tll_closed c3162tlr_closed
theorem c3162trl_closed : every (GhostNGram.checkLocal c3162M c3162S 2) c3162trl.values = true := by
  decide +kernel
theorem c3162trr_closed : every (GhostNGram.checkLocal c3162M c3162S 2) c3162trr.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 2) c3162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23219669534) c3162trl c3162trr (by decide +kernel) c3162trl_closed c3162trr_closed
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 2) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1875022675113) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 10252316677
noncomputable def c3163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c3f03cfc003c4fff0000c0f0f0033c0303c
noncomputable def c3163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcff3fc8f00e3fc380f320fff7c0323c0cbc3f2
noncomputable def c3163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3163tl c3163tr
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3163t⟩
theorem c3163tl_closed : every (GhostNGram.checkLocal c3163M c3163S 2) c3163tl.values = true := by
  decide +kernel
theorem c3163tr_closed : every (GhostNGram.checkLocal c3163M c3163S 2) c3163tr.values = true := by
  decide +kernel
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 2) c3163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3163tl c3163tr (by decide +kernel) c3163tl_closed c3163tr_closed
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 14092316677
noncomputable def c3164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc433fd003c4f3fcfcff0f3f1fc3f0303c0c3f0f0f0000c3c0f0fc3c033fc
noncomputable def c3164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fff3c33bf0ce0ffffc00e3c03bc032fcff700323c0cbf00e
noncomputable def c3164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3164tl c3164tr
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3164t⟩
theorem c3164tl_closed : every (GhostNGram.checkLocal c3164M c3164S 2) c3164tl.values = true := by
  decide +kernel
theorem c3164tr_closed : every (GhostNGram.checkLocal c3164M c3164S 2) c3164tr.values = true := by
  decide +kernel
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 2) c3164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3164tl c3164tr (by decide +kernel) c3164tl_closed c3164tr_closed
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 15372316677
noncomputable def c3165t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc0323c0c8f00e0c3f000f1000c0f0f00c0f033fd
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3165t⟩
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 2) c3165t.values = true := by
  decide +kernel
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 16652316677
noncomputable def c3166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc4c3f1003c700f100fc4303c0c3f300f0000c000f03c3c330fc
noncomputable def c3166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ffccfff0cf3b33ce03fff000e3c03bc032ccff400323c0c8c0ce
noncomputable def c3166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3166tl c3166tr
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3166t⟩
theorem c3166tl_closed : every (GhostNGram.checkLocal c3166M c3166S 2) c3166tl.values = true := by
  decide +kernel
theorem c3166tr_closed : every (GhostNGram.checkLocal c3166M c3166S 2) c3166tr.values = true := by
  decide +kernel
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 2) c3166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3166tl c3166tr (by decide +kernel) c3166tl_closed c3166tr_closed
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 20492316677
noncomputable def c3167tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcb7377c5a90a9cddf16a4ca7377c5a90adcddf16a4000b77c523000280076a4000000006000005df1180000a0001230002ddf16a4
noncomputable def c3167tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xadd5df1bc8d4b377c5ad0a9d5df1bc8ca7577c6f20adcddf16b4000b77c5ad0a9cddf16b4ca7377c5ad32dcddf16b4
noncomputable def c3167tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3654176151204) c3167tlll c3167tllr
noncomputable def c3167tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xadcddf14dcd4b2001d370a9cddf14dcca7377c53735250007bd04e52001ef41b948007bd09652001ef400568007bd0
noncomputable def c3167tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ba900f7ca9cb7203dde9752c80f77a54ea403df2a729c80f77a50000000ca040003e232812a7203dde94adc80f77a5
noncomputable def c3167tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495262360796) c3167tlrl c3167tlrr
noncomputable def c3167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495396580296) c3167tll c3167tlr
noncomputable def c3167trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5480003824e5af8df3a5b96be37ce9965af8df3a6594be37ce90152f8df3a5394be37ce96e52f8df3a4056be37ce9
noncomputable def c3167trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32dd00f793e2a7403de4fb29d00f793e2b7403de4fb5250000a1e92a80000e08ada0000382965200028780568000a1e
noncomputable def c3167trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3477312897922) c3167trll c3167trlr
noncomputable def c3167trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eef897965a7bbf5193a9000755e6ea4001d5793969eefd464e527bbf519b949eefd46015a7bbf519b969eefd46
noncomputable def c3167trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ba91eef8e76e5a7bbe39e5969eef8e74ea47bbe39c0569eef8e74e527bbe39db949eef8e796527bbe39d3969eef8e7
noncomputable def c3167trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22715234535) c3167trrl c3167trrr
noncomputable def c3167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22715235654) c3167trl c3167trr
noncomputable def c3167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672102325) c3167tl c3167tr
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf7bbe27bbc0038000), (unpackWindows 22 3 5 0x32dd15baca7454eb52ce5b92b7394e4a9cb7524ea52cb5b96a72d015ba92a594b7294e5202a40028000), c3167t⟩
theorem c3167tlll_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167tlll.values = true := by
  decide +kernel
theorem c3167tllr_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167tllr.values = true := by
  decide +kernel
theorem c3167tll_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3654176151204) c3167tlll c3167tllr (by decide +kernel) c3167tlll_closed c3167tllr_closed
theorem c3167tlrl_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167tlrl.values = true := by
  decide +kernel
theorem c3167tlrr_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167tlrr.values = true := by
  decide +kernel
theorem c3167tlr_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495262360796) c3167tlrl c3167tlrr (by decide +kernel) c3167tlrl_closed c3167tlrr_closed
theorem c3167tl_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495396580296) c3167tll c3167tlr (by decide +kernel) c3167tll_closed c3167tlr_closed
theorem c3167trll_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167trll.values = true := by
  decide +kernel
theorem c3167trlr_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167trlr.values = true := by
  decide +kernel
theorem c3167trl_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3477312897922) c3167trll c3167trlr (by decide +kernel) c3167trll_closed c3167trlr_closed
theorem c3167trrl_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167trrl.values = true := by
  decide +kernel
theorem c3167trrr_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167trrr.values = true := by
  decide +kernel
theorem c3167trr_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22715234535) c3167trrl c3167trrr (by decide +kernel) c3167trrl_closed c3167trrr_closed
theorem c3167tr_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22715235654) c3167trl c3167trr (by decide +kernel) c3167trl_closed c3167trr_closed
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 2) c3167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672102325) c3167tl c3167tr (by decide +kernel) c3167tl_closed c3167tr_closed
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 21772316677
noncomputable def c3168tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa03dded4bb900f7ca9cee403df2a40005df1281dcb2001d3700000003281dcb203dde977250007bd0cef27bbf7125948007bd0000a7bbf7100000000180000a000123000280076a42ef27bbf7100568007bd0
noncomputable def c3168tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33b91eef8e700007bbe25cbb91eef8e72ee4001d57805d80f793ede7603de4fb3b9000755edc940002878ada00003829652000287b29a0000382de7777c7324054800038292a80000e080568000a1e
noncomputable def c3168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25197223113) c3168tl c3168tr
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bbc0038000), (unpackWindows 12 3 5 0xde7602ef3bc9779dcb39dc8bb900addc952ca40028000), c3168t⟩
theorem c3168tl_closed : every (GhostNGram.checkLocal c3168M c3168S 2) c3168tl.values = true := by
  decide +kernel
theorem c3168tr_closed : every (GhostNGram.checkLocal c3168M c3168S 2) c3168tr.values = true := by
  decide +kernel
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 2) c3168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25197223113) c3168tl c3168tr (by decide +kernel) c3168tl_closed c3168tr_closed
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 23052316677
noncomputable def c3169tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x8162800076d80014d0001db6025d2400076d8167490001db6075d2400076d8000050001cd2401d2400076d8000050000090c0000000000c0000003d51c30000014f547243057490001db60
noncomputable def c3169tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x540f55f6e0007503d57db8025d74f55f25b1675d3d57c96c75d74f55f25b2059d3d57c96c01d74f55f25b0525d3d57c96c00074f55f25b0015d3d57c96c74974f55f25b0575d3d57c96c
noncomputable def c3169tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 569121821542764) c3169tllll c3169tlllr
noncomputable def c3169tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x25d48f55f6e0167523d57db8081648f55f6e0007523d57db8015d48f55f6e0001523d57db8014948f55f6e01d7503d57db8025d40f55f6e0167503d57db8000048f55f6e01d2523d57db80
noncomputable def c3169tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x75d0076cf2515d7401db3c94525d0076cf257497401db3c96059d0076cf250000151c31404001d0076cf2514960f55f6e01d2583d57db800000000031404015d0076cf25
noncomputable def c3169tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518223193168768) c3169tllrl c3169tllrr
noncomputable def c3169tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96002138168192) c3169tlll c3169tllr
noncomputable def c3169tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x7497557db7506059d55f6dd410007557db7504015d55f6dd411497557db750588160076dd290001401db3cd508160076dd2959d7401db3c95d75d0076cf254a05801db74a4000555f6dd41
noncomputable def c3169tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x974955f6dd4959d2557db7524014955f6dd4901d2557db7524574955f6dd4975d7557db7504000055f6dd4915d7557db7504975d55f6dd4159d7557db7504000555f6dd49
noncomputable def c3169tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8097455594817) c3169tlrll c3169tlrlr
noncomputable def c3169tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x25d7557db7525675d55f6dd498167557db7524075d55f6dd4915d7557db7524015d55f6dd491497557db7525881655f6dd494205957db7525281655f6dd490007557db7525d25d55f6dd49
noncomputable def c3169tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x53580000070200001b3d51c080149000007027496000001c0962980000070225d2557db7585674955f6dd610052557db7584074955f6dd6115d2557db7585d74955f6dd61
noncomputable def c3169tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518270850882889) c3169tlrrl c3169tlrrr
noncomputable def c3169tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518184951536969) c3169tlrl c3169tlrr
noncomputable def c3169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 166425695538981) c3169tll c3169tlr
noncomputable def c3169trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1d75b3d54098575d6cf5502614975b3d54099d25d6cf5502681675b3d5409800056cf5502600075b3d54098014d0000181e59d240000607a058a0000181e00525b3d56078015d6cf55026
noncomputable def c3169trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x54076cf815807501db3e0565928001db58f9d4a00076d63e2588001db58f804a00076d63e1528001db58f854200076d63e59d75b3d54099d75d6cf550267508001db58f894a00076d63e
noncomputable def c3169trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 166427515768870) c3169trlll c3169trllr
noncomputable def c3169trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x25d4876cf815967521db3e0568164876cf815807521db3e05615d4876cf815801521db3e0561494876cf8159d7501db3e05625d4076cf815967501db3e0560004876cf8159d2521db3e056
noncomputable def c3169trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x96206cf55f5a42058000729b894a06cf55f5a59281b3d57d69d4a06cf55f5a75081b3d57d6804a06cf55f5a1496076cf8159d2581db3e05615081b3d57d6854a06cf55f5a
noncomputable def c3169trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518222662328406) c3169trlrl c3169trlrr
noncomputable def c3169trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96001607327830) c3169trll c3169trlr
noncomputable def c3169trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x4a059b3d549d988166cf5527659d25b3d549d9d7496cf5527642059b3d549d807496cf5527615d25b3d549d800056cf5527662058000729b800006cf5527600525b3d549d897496cf55276
noncomputable def c3169trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x7496cf5587e15d25b3d561f8975d6cf5527659d75b3d549d9d75d6cf5527681675b3d549d8075d6cf5527600575b3d549d8525d6cf5527674975b3d549d8575d6cf55276
noncomputable def c3169trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 126382068342) c3169trrll c3169trrlr
noncomputable def c3169trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x75d2476cf55dd08161db3d57715d2476cf55dc97491db3d57759d2476cf55dc00051db3d5770052476cf55dc00001db3d51759d25b3d561f9d7496cf5587e0000076cf55dc07491db3d577
noncomputable def c3169trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1675d1db3d57775d7476cf55dc075d1db3d57715d7476cf55dc975d1db3d5771497476cf55ddd25d1db3d5776205876cf55dc001d1db3d5770057476cf55de059d1db3d577
noncomputable def c3169trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 325550429427063) c3169trrrl c3169trrrr
noncomputable def c3169trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 166341616425086) c3169trrl c3169trrr
noncomputable def c3169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 325549931219566) c3169trl c3169trr
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1828016662) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0xf55f0076db3d51db3cf5470001c0000), (unpackWindows 49 3 6 0x96207528164a02528054a001281d42015081d75d59d74975d15d74075d81675d25d14974015d00075d2581496188164a059081675d49675225d48575201d4a059274948525200548001275d41675025d40575001d40015000536058a75d25674925d24574901d240149000140000), c3169t⟩
theorem c3169tllll_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tllll.values = true := by
  decide +kernel
theorem c3169tlllr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tlllr.values = true := by
  decide +kernel
theorem c3169tlll_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 569121821542764) c3169tllll c3169tlllr (by decide +kernel) c3169tllll_closed c3169tlllr_closed
theorem c3169tllrl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tllrl.values = true := by
  decide +kernel
theorem c3169tllrr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tllrr.values = true := by
  decide +kernel
theorem c3169tllr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518223193168768) c3169tllrl c3169tllrr (by decide +kernel) c3169tllrl_closed c3169tllrr_closed
theorem c3169tll_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96002138168192) c3169tlll c3169tllr (by decide +kernel) c3169tlll_closed c3169tllr_closed
theorem c3169tlrll_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tlrll.values = true := by
  decide +kernel
theorem c3169tlrlr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tlrlr.values = true := by
  decide +kernel
theorem c3169tlrl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8097455594817) c3169tlrll c3169tlrlr (by decide +kernel) c3169tlrll_closed c3169tlrlr_closed
theorem c3169tlrrl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tlrrl.values = true := by
  decide +kernel
theorem c3169tlrrr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tlrrr.values = true := by
  decide +kernel
theorem c3169tlrr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518270850882889) c3169tlrrl c3169tlrrr (by decide +kernel) c3169tlrrl_closed c3169tlrrr_closed
theorem c3169tlr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518184951536969) c3169tlrl c3169tlrr (by decide +kernel) c3169tlrl_closed c3169tlrr_closed
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 166425695538981) c3169tll c3169tlr (by decide +kernel) c3169tll_closed c3169tlr_closed
theorem c3169trlll_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trlll.values = true := by
  decide +kernel
theorem c3169trllr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trllr.values = true := by
  decide +kernel
theorem c3169trll_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 166427515768870) c3169trlll c3169trllr (by decide +kernel) c3169trlll_closed c3169trllr_closed
theorem c3169trlrl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trlrl.values = true := by
  decide +kernel
theorem c3169trlrr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trlrr.values = true := by
  decide +kernel
theorem c3169trlr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518222662328406) c3169trlrl c3169trlrr (by decide +kernel) c3169trlrl_closed c3169trlrr_closed
theorem c3169trl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96001607327830) c3169trll c3169trlr (by decide +kernel) c3169trll_closed c3169trlr_closed
theorem c3169trrll_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trrll.values = true := by
  decide +kernel
theorem c3169trrlr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trrlr.values = true := by
  decide +kernel
theorem c3169trrl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 126382068342) c3169trrll c3169trrlr (by decide +kernel) c3169trrll_closed c3169trrlr_closed
theorem c3169trrrl_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trrrl.values = true := by
  decide +kernel
theorem c3169trrrr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trrrr.values = true := by
  decide +kernel
theorem c3169trrr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 325550429427063) c3169trrrl c3169trrrr (by decide +kernel) c3169trrrl_closed c3169trrrr_closed
theorem c3169trr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 166341616425086) c3169trrl c3169trrr (by decide +kernel) c3169trrl_closed c3169trrr_closed
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 325549931219566) c3169trl c3169trr (by decide +kernel) c3169trl_closed c3169trr_closed
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 2) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1828016662) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 143428677
noncomputable def c3170tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2fd9f5f4015e397fba0055cb1fee801578c7fba000280077ac000000006034828000180000a00016300007d9fed0
noncomputable def c3170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17ab0072c7d052c397d9d414b4b1f675052d8c7d9d4002e3fd82d0000000ca0400033fd2817e90000e454002cbfd83d
noncomputable def c3170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2174327194241) c3170tll c3170tlr
noncomputable def c3170trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xabd0e58fda2bf401cbe8800a4becfda00298fb3f680007fb0a165ead2c631f57ab6318c7d01560000e080578000d1e
noncomputable def c3170trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa63fdb432af52c7ecccabd631fb3300292ff6d0cafd00004032af58c63f68055cbecd7e01578fb35f8abd0e5fb33
noncomputable def c3170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 738007814106) c3170trl c3170trr
noncomputable def c3170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1626465471613) c3170tl c3170tr
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x318fcb1f1cbff67f1fecbfdc6312c6072c0072c7d92fb00018000), (unpackWindows 8 3 5 0x2bf455e800a00af0156fd200028000), c3170t⟩
theorem c3170tll_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170tll.values = true := by
  decide +kernel
theorem c3170tlr_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170tlr.values = true := by
  decide +kernel
theorem c3170tl_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2174327194241) c3170tll c3170tlr (by decide +kernel) c3170tll_closed c3170tlr_closed
theorem c3170trl_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170trl.values = true := by
  decide +kernel
theorem c3170trr_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170trr.values = true := by
  decide +kernel
theorem c3170tr_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 738007814106) c3170trl c3170trr (by decide +kernel) c3170trl_closed c3170trr_closed
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 2) c3170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1626465471613) c3170tl c3170tr (by decide +kernel) c3170tl_closed c3170tr_closed
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 143436677
noncomputable def c3171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4cfc00c0c3030f3cfc
noncomputable def c3171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0f003c337c32f038303
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3171t⟩
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tl.values = true := by
  decide +kernel
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tr.values = true := by
  decide +kernel
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 143500677
noncomputable def c3172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4cfc00c0c3030f3cfc
noncomputable def c3172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc32f0380fdcfc4ff1ffc70fd
noncomputable def c3172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3172tl c3172tr
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3172t⟩
theorem c3172tl_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tl.values = true := by
  decide +kernel
theorem c3172tr_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tr.values = true := by
  decide +kernel
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3172tl c3172tr (by decide +kernel) c3172tl_closed c3172tr_closed
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 143516677
noncomputable def c3173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4cfc00c0c3030f3cfc
noncomputable def c3173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f003c3f7c32f0383c3
noncomputable def c3173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3173tl c3173tr
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3173t⟩
theorem c3173tl_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tl.values = true := by
  decide +kernel
theorem c3173tr_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tr.values = true := by
  decide +kernel
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3173tl c3173tr (by decide +kernel) c3173tl_closed c3173tr_closed
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 207364677
noncomputable def c3174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc32f03bff1cfc4ff100cb0f1f3f00f130f003003c30f033f03f1
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3174t⟩
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  decide +kernel
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 463428677
noncomputable def c3175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f0fcfc03ff0033c0fcf0000c3f0303c3c033f0
noncomputable def c3175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc43f313fcc400f13c0c433310c0f030fc0f3f00f31
noncomputable def c3175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c3175tll c3175tlr
noncomputable def c3175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc38f00e0cc380f0e3ff34f0320cf340fcd0ff340f32
noncomputable def c3175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfc3f0f0c0fc333f0c03c3f000cc0c33330cc3c3
noncomputable def c3175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c3175trl c3175trr
noncomputable def c3175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c3175tl c3175tr
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3175t⟩
theorem c3175tll_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175tll.values = true := by
  decide +kernel
theorem c3175tlr_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175tlr.values = true := by
  decide +kernel
theorem c3175tl_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c3175tll c3175tlr (by decide +kernel) c3175tll_closed c3175tlr_closed
theorem c3175trl_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175trl.values = true := by
  decide +kernel
theorem c3175trr_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175trr.values = true := by
  decide +kernel
theorem c3175tr_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c3175trl c3175trr (by decide +kernel) c3175trl_closed c3175trr_closed
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 2) c3175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c3175tl c3175tr (by decide +kernel) c3175tl_closed c3175tr_closed
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 527364677
noncomputable def c3176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec00cc32f0c8c0e33f3cfc00c0c3c03f00f1
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3176t⟩
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176t.values = true := by
  decide +kernel
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 8271364677
noncomputable def c3177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f3cfc03c7c3c00c003c30f00fc
noncomputable def c3177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc03303bc0ec00fc03
noncomputable def c3177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3177tl c3177tr
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3177t⟩
theorem c3177tl_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177tl.values = true := by
  decide +kernel
theorem c3177tr_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177tr.values = true := by
  decide +kernel
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3177tl c3177tr (by decide +kernel) c3177tl_closed c3177tr_closed
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 10831364677
noncomputable def c3178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c43f100c8cfc00c00f030f3cfc
noncomputable def c3178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303f003303bc0e000cc03
noncomputable def c3178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3178tl c3178tr
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3178t⟩
theorem c3178tl_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tl.values = true := by
  decide +kernel
theorem c3178tr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tr.values = true := by
  decide +kernel
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3178tl c3178tr (by decide +kernel) c3178tl_closed c3178tr_closed
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 21071364677
noncomputable def c3179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7cfc03c40fc00c00f030f0cfc
noncomputable def c3179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc03303bc0ec00fc03
noncomputable def c3179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3179tl c3179tr
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3179t⟩
theorem c3179tl_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tl.values = true := by
  decide +kernel
theorem c3179tr_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179tr.values = true := by
  decide +kernel
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3179tl c3179tr (by decide +kernel) c3179tl_closed c3179tr_closed
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 23631364677
noncomputable def c3180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff233cbcf2f0c80f10fc40f23ff3cfc0ff0c3c00c03f033f3ffc
noncomputable def c3180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fff0ff0ffc0ffc0300fcc3fc00cfceff38ccef0380cef338c03
noncomputable def c3180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3180tl c3180tr
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3180t⟩
theorem c3180tl_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tl.values = true := by
  decide +kernel
theorem c3180tr_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180tr.values = true := by
  decide +kernel
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3180tl c3180tr (by decide +kernel) c3180tl_closed c3180tr_closed
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 719428677
noncomputable def c3181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03ccf30ef00ccf332f0334f0323c03b3cfccc3f03cfccc0f00030cc0c0303c0c3f000f1
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c3181t⟩
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181t.values = true := by
  decide +kernel
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 719500677
noncomputable def c3182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc32f0380fd3fc7ff1c3f43f103c70f133f003030c0c3cf3f33f1
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3182t⟩
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  decide +kernel
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 719516677
noncomputable def c3183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf033f0cbc0e0fcc0fd03c70f133f003030c0c3cf3f30fd
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3183t⟩
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183t.values = true := by
  decide +kernel
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 783428677
noncomputable def c3184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f1c3c4c0d33f3cfc00c3c3030f0c31
noncomputable def c3184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cff0e00cf0330c3b30e003b00ef038f0e
noncomputable def c3184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3184tl c3184tr
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3184t⟩
theorem c3184tl_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tl.values = true := by
  decide +kernel
theorem c3184tr_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tr.values = true := by
  decide +kernel
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3184tl c3184tr (by decide +kernel) c3184tl_closed c3184tr_closed
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 1039372677
noncomputable def c3185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c3f0cfcf3f0c3c00c0cf0f3c00fc
noncomputable def c3185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef03bfcd0f373cd3f37c32
noncomputable def c3185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3185tl c3185tr
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3185t⟩
theorem c3185tl_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tl.values = true := by
  decide +kernel
theorem c3185tr_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185tr.values = true := by
  decide +kernel
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3185tl c3185tr (by decide +kernel) c3185tl_closed c3185tr_closed
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 1039380677
noncomputable def c3186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfc00c40f1f3c0c3c00c0c3033c0cfc
noncomputable def c3186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ff37c32f03b3cd03370cd0f34fcd
noncomputable def c3186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3186tl c3186tr
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3186t⟩
theorem c3186tl_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tl.values = true := by
  decide +kernel
theorem c3186tr_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tr.values = true := by
  decide +kernel
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3186tl c3186tr (by decide +kernel) c3186tl_closed c3186tr_closed
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 1039420677
noncomputable def c3187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c43ff00c0f030fc3c3c03cf0000c03f300c3c033f0
noncomputable def c3187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cc0fcd3c0c8f00e0333403cd03cc400f103c3433cd
noncomputable def c3187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c3187tl c3187tr
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3187t⟩
theorem c3187tl_closed : every (GhostNGram.checkLocal c3187M c3187S 2) c3187tl.values = true := by
  decide +kernel
theorem c3187tr_closed : every (GhostNGram.checkLocal c3187M c3187S 2) c3187tr.values = true := by
  decide +kernel
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 2) c3187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c3187tl c3187tr (by decide +kernel) c3187tl_closed c3187tr_closed
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 1039452677
noncomputable def c3188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cfffd0ff4ffdf0c8cfcf3f3cf000c0cf030f00f1
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3188t⟩
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  decide +kernel
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
