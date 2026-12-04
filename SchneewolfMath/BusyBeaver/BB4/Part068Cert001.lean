import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part068
noncomputable def c97M : Machine 4 := unpackMachine4 854695287
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc4331ccc7031cc3003130c700c330000c0300000c003300c30030c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300cc3330338c0e3c3b0cec308f02030b33dc0f433d3008cc2
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 854711287
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c43310c3000cc0333000003000c30330c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33303cf0ce3c380ce00cf0c23308f02c0f4c020308c0e
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 854719287
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf300338003303308300200308300e00cc400310c0c4000c00000c00000c30003d
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 857767287
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0330c0003330000030000c000c0
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xb3313cc4c31cc30031c0c4331
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c100tll c100tlr
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0330ccc0ce3038f0ec33800ec308cc23c08c020c0b302030b00e
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 860967287
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc308c0c2f030800c2cc0c43002c030b0031f00300031c0030000030000000c300303031
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcccf33333cccfc333c0cccc3330cccf0033f03380033c0338f0c2fc30800ce303380333
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 2163367287
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c403cc000c4000c00000c00000f000f0c
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c003300fcc00fe0c00800c20330830fe
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 4723367287
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33103cc400310033003cc0c0c4000c00c3000c000000c00000f000f0c
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00cf000cc00f300fcc303e003f80cc20c00800c2000f830fe
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 6003367287
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3100f3000310c0c4000c00000c00000f000f0c
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c03f30003c30fe003080cc2003f80033
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 8563367287
noncomputable def c105tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf00303000300c0c00c300030030c0000003000030000cc00
noncomputable def c105tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc0c300c0cc3030cc0c00033000c00f0303c030f00c00c
noncomputable def c105tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c105tlll c105tllr
noncomputable def c105tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccc0f300cccc3330cccc0033300cc03c330f0c33c30c0cc
noncomputable def c105tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3133cc43c310ccc40f31030c70c31c00c4c0310c0c4cc31
noncomputable def c105tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c105tlrl c105tlrr
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c105tll c105tlr
noncomputable def c105trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc233308c0c20c3080cc20fc0800c20c0083c020cc0b00c2
noncomputable def c105trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfe0f3fb00fe0c3f80cfe0ccf83f3e0cf08303e0f0f800fe
noncomputable def c105trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c105trll c105trlr
noncomputable def c105trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3c33cf0f33003cf00f300ccf0333c00cc0c33c30cc0f33
noncomputable def c105trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333f030f03c3f0f0f0303f0c0fc0fcc000fc003c030f
noncomputable def c105trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c105trrl c105trrr
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xccc00), c105t⟩
theorem c105tlll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlll.values = true := by
  decide +kernel
theorem c105tllr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tllr.values = true := by
  decide +kernel
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c105tlll c105tllr (by decide +kernel) c105tlll_closed c105tllr_closed
theorem c105tlrl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlrl.values = true := by
  decide +kernel
theorem c105tlrr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlrr.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c105tlrl c105tlrr (by decide +kernel) c105tlrl_closed c105tlrr_closed
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trll.values = true := by
  decide +kernel
theorem c105trlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trlr.values = true := by
  decide +kernel
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c105trll c105trlr (by decide +kernel) c105trll_closed c105trlr_closed
theorem c105trrl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trrl.values = true := by
  decide +kernel
theorem c105trrr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trrr.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c105trrl c105trrr (by decide +kernel) c105trrl_closed c105trrr_closed
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 9843367287
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303100cc400cc00f30003100030030c00000c00000f000f0c
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0033c0033003cc03f30c0f800fe0c00800c20330830fe
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 11123367287
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33103cc400310033003cc0c0c4000c00c3000c000000c00000f000f0c
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00cf000cc00f300fcc303e003f800c20c00803020330830fe
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 12403367287
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c33000c300300f0cc0f00c3c000000c00000f00000c
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00b0f3133cc43f31c00c4303100f3303cc000c40f31
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f83cc2003fb00fe0330b0cc2c0308c0c20c308ccc2
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03f3c0fcc00cfc00cc0333c33f83cfe000cf0333
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 17523367287
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc403cc000c43031000300f0c00000c00000f0000cc
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff000cc03f3000fc00fe003080cc20c0f830fe
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 2) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 18803367287
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2af4800030200011caa264cc480003023312000a264003472a64400000008a06af4800289965aa28e74f00660a33b24000c28e54c1e930000100000000004018930000100000c0009852baa8a39d3c
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb5740146b9f55d0051ae7aeaa0009f1c0660a394ab65aa0009f1cccb0051acfb55e000122ccc480519e60198000122ed578051ca600019544c080660051ca6d55e014729b557800048b
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xa3900a31ca80010000), (unpackWindows 12 3 5 0xd5756ae8ccb575565abaabed5780ccabd266240030000), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 21363367287
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c403cc000c4000c00000c00000f000f0c
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003300fcc00fe0c00800c20330830fe
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 22643367287
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3100f3000310c0c4000c00000c00000f000f0c
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c3f8003300fcc0fc20c00800c20330800fe
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 23923367287
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc403cc000c43031000300f0c00000c00000f0000cc
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff000cc03f3000fc00fe003080cc200f0830fe
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 2) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 25203367287
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c403cc000c4000c00000c00000f000f0c
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003300fcc00fe0c00800c20330830fe
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 2166567287
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0fe03083c200cc3f100c4c310330000c00000c0f30c02
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 4726567287
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8c3103c43f103303cc00030000030031
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0fe03083c200f83fe
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 6006567287
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0fe03083c200cc3f100c4c310330000c00000c0f30c02
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 8566567287
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7264a8d14e1c9c0002744002428d14e1c990a345380024a8d14e1c990a377340024a8ddcd0003000271400000000401c930000100002428ddcd1c992a37734
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xce4c68a8c9c3931a2a3240032a376b97270a8ddae4000468a8c9c392000a2640030a376b972711a29d1000000022813392000a265c9c0a376b9
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 879273796) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3393454714b0e4d151c524e1d4546e98ce48051c52c39201471480670051ba64e1c0146e980005151302c3920000c08000004530200011bb64680675151ba6
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1275151a5f4c9d454697d3872a344ab049c014697d3270051a5f019c28d12ad3870a344abc3931bb6588067000048b4e1c000122c0672a344ab
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886045596002) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 885971223298) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2a37146ea8d051a515100a31a280010000), (unpackWindows 9 3 5 0x39387264004938700cec39267240030000), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 879273796) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886045596002) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 2) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 885971223298) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 12406567287
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x308ff130083f1c0c4c31cfc73ccc3303ccc030000c00000c0330031
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0ccc033c0cf3330ff80fec3fb3c233083c23f0b3fe
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 14966567287
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x85d7762c832775dd8b0008557762c832755dd8b26c9d57762c002027d58b20c989f562c000000004018930000100000c00098526c989f562c
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x832755dd6c60c989f55b19b2627d56c400855775b133120009e666c48002799832600098f26c9800263c00000008a0400309f55b1
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665527866924) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eeb8420418faaef380003eab81a0198013ea99936004faa633120000c0a6c48000302002175dd6c60c9dd775b19b2775dd6c40000045302
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x64d8bbae77c1063eab9df64d8faae77c1062eeb9df64d8000122c106004f9d70418bbaef399362eebbce0198000122d936004f9d7
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732548148174) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665519478193) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaef55dc4fa804f5dd6faac0010000), (unpackWindows 10 3 5 0x26c9c1930020c9b010600cc9b1266240030000), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665527866924) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732548148174) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665519478193) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 22646567287
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c403130c40cc000300000303cc
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0fe30080c20f08033
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 23926567287
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc0fe03083c200cc3f100c4c310330000c00000c0f30c02
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 3449767287
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03083c203f803130c400c00030000330c02
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 8569767287
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03083c203f803130c400c00030000330c02
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 16249767287
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03083c203f803130c400c00030000330c02
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 21369767287
noncomputable def c126tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3000cc0300c00003000cc030c0
noncomputable def c126tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc703103330cc00c4c31
noncomputable def c126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c126tll c126tlr
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f300fc03303fb0fe0cccc3ecf08fc23308f02030b0c20f08f3e
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c126t⟩
theorem c126tll_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tll.values = true := by
  decide +kernel
theorem c126tlr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tlr.values = true := by
  decide +kernel
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c126tll c126tlr (by decide +kernel) c126tll_closed c126tlr_closed
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 8572967287
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0083c310fcc43031333300031030c40c0c30f00000c03c00000030000cc0033c00c0cc
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfc303f0f0f00fcc0c3303ccf000f0f3f830fe033f833c20fc0800c2003f80033
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 9852967287
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf000cc03f3003f800c20330830fe03cc400310c0c4000c00000c00003c303002
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 21372967287
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x308303103cc43002000300f0c00000c00003f000031
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff00fcc0ff300ffc3ffe003f830fe0cff80033
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 22652967287
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3103c43f103303cc00030000030031
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcc03f03fcffe0f080fe33f8033
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1024167287
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f303080330ccc30c00c43c000000c00030331
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 3648167287
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03083c200cc031000000c03300f1
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 4928167287
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c20f0803300c40f1000000c0330002
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 15168175287
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00d03083c203300310000c0000300f1
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 15168183287
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00d03083c203300310000c0000300f1
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 15168191287
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c20f0803103c400c0000c00033000d
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 15168199287
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00d03083c203300310000c0000300f1
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 15168215287
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00d03083c203300310000c0000300f1
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 15168223287
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00d03083c203300310000c0000300f1
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 15168231287
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00080c20f0803103c400c0000c00033000d
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 15168239287
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00d03083c203300310000c0000300f1
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 15168255287
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc03d03083c203300310000c0000300f1
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 15168279287
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f100f4c3d00300cc0000c00f000031
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3300fcc3f0f0803333f7cfd0308c33
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 15168303287
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc03d03083c203300310000c0000300f1
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 15168311287
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc03d03083c203300310000c0000300f1
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 16451367287
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0c20f080ce00c4c31000000c03300f1
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 16457767287
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e03083c20338c3103c40cc000000c00c4002
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 16460967287
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0c20f080ce00c4c31000000c03300f1
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 16467367287
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c400f10c3c43331030c43c310fcc40031003300ccc00030000000c000f00030303031
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0c3f00cfc0f33030cc0333000fc0fce0333803ce00f0833f10ffc400c2003380033
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 16476967287
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf10cfc400f10c3c40cf103330003100000000c003303031
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc033303ccc003f00f380fce0030803c2003380033
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 16483367287
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c4c3100c703103c40ccc33300c000000c3030ccc
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc0330ffb3fec0ccfc203f83c2c308cc2cf0b0fe
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 16489767287
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230c7c3103c40cc00030000030031
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfe00cc0fe0f08c3ef0f8cfe
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 16492967287
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffcfe03f8cfe00cc0c2f0c40f100c400000300cc30c43c2
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 16505767287
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0c20f080fe00c4c31000000c03300f1
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 17747367287
noncomputable def c155tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30c00c0c033300030000000c000330030300
noncomputable def c155tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033000ccc0330cc0c300300c0cc3030c30c
noncomputable def c155tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196620) c155tlll c155tllr
noncomputable def c155tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30c43031030c40031c3330cccc30f330031
noncomputable def c155tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c40cf1c33c700f10f0c43331003c4c0f1
noncomputable def c155tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c155tlrl c155tlrr
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c155tll c155tlr
noncomputable def c155trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c23030830c20f30800c20c0083c020cc0b00c2
noncomputable def c155trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0338330e00338300e30f0833c20ff083c0e
noncomputable def c155trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c155trll c155trlr
noncomputable def c155trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cc0333c0ccc0c33c33380033c00cf0c33
noncomputable def c155trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33ff033fc03ff0c3f000ff003f030fc033f
noncomputable def c155trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c155trrl c155trrr
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xccc00), c155t⟩
theorem c155tlll_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tlll.values = true := by
  decide +kernel
theorem c155tllr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tllr.values = true := by
  decide +kernel
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196620) c155tlll c155tllr (by decide +kernel) c155tlll_closed c155tllr_closed
theorem c155tlrl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tlrl.values = true := by
  decide +kernel
theorem c155tlrr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tlrr.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c155tlrl c155tlrr (by decide +kernel) c155tlrl_closed c155tlrr_closed
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trll_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trll.values = true := by
  decide +kernel
theorem c155trlr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trlr.values = true := by
  decide +kernel
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c155trll c155trlr (by decide +kernel) c155trll_closed c155trlr_closed
theorem c155trrl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trrl.values = true := by
  decide +kernel
theorem c155trrr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trrr.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c155trrl c155trrr (by decide +kernel) c155trrl_closed c155trrr_closed
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 17756967287
noncomputable def c156tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c30000cc0030c00c33300c3c000000c00030300cfc0
noncomputable def c156tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3133330c3cc33f300ccc0033300cc303330ccc
noncomputable def c156tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c156tlll c156tllr
noncomputable def c156tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c40cf1c33c4ccf1003c700f10c0c433310fcc4c0f1
noncomputable def c156tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc2c0308c0c20c3083f0233fc430020cc0800c2
noncomputable def c156tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c156tlrl c156tlrr
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c156tll c156tlr
noncomputable def c156trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3383f0e0033b00ce0ff08300ec0f08c3c20cf08330e
noncomputable def c156trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330ff380033c00cf03cec33383cce00f3833ce
noncomputable def c156trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c156trll c156trlr
noncomputable def c156trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00ff03f3c3fcc003f33ccf00f330ccc0f33c3ccf0cf3
noncomputable def c156trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fffc03ff0cffc0ffc0f3fc30fc033fc0cff0f3f
noncomputable def c156trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3135) c156trrl c156trrr
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c156t⟩
theorem c156tlll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlll.values = true := by
  decide +kernel
theorem c156tllr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tllr.values = true := by
  decide +kernel
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c156tlll c156tllr (by decide +kernel) c156tlll_closed c156tllr_closed
theorem c156tlrl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlrl.values = true := by
  decide +kernel
theorem c156tlrr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlrr.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c156tlrl c156tlrr (by decide +kernel) c156tlrl_closed c156tlrr_closed
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trll.values = true := by
  decide +kernel
theorem c156trlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trlr.values = true := by
  decide +kernel
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c156trll c156trlr (by decide +kernel) c156trll_closed c156trlr_closed
theorem c156trrl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trrl.values = true := by
  decide +kernel
theorem c156trrr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trrr.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3135) c156trrl c156trrr (by decide +kernel) c156trrl_closed c156trrr_closed
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 17763367287
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cf130c4031c0c40f1c330c0c033000c0003000c030ccc
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f00cc3fecffb03303fb3c23f08cc2030b0c20f0b0fe
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 17772967287
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0230c7c3103c40cc00030000030031
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00cc03f30fccfe03083c203fbcfe
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 17779367287
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc203fc4300203cc400310c0c400f100f300f0c0033003c000000c000000300fcc
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff000fc03f303fcc00ff0fff830fe0cff8303e00f080fc2003f80033
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 17788967287
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3103c43f103303cc00030000030031
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f300fc0ff33f8ffe0f08c3e03f8033
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 19008175287
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c20f0803300c40f1000000c03300cd
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 19008183287
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f03083c200cc0f100340cc000000c00c40cd
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 19008215287
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30803cd03f3400cd003c40cf1033340031003300ccc00030000000c000f00030300c31
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0c3f00cfc3ff30f3cc33f3000fc3f330cccc0f330f0cc00330c0cc0c3300ccc30f3
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 19008223287
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd303433103c43f103303cc000000c0c30031
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f083cd3f37fcd0334ccd0c34f0dfc37ccd
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f33ccff3330cfc330ccc0f3
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 19008239287
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f10fc40cd03303cc000000c0c30031
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300ccc33f0cc0c20f34fcdff343c2
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3fcfff300ffcf3fccc0f333cc3f3
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 19008295287
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35ad013dd4cb43204f753219d013dd4cceb404f753000b27ab83c000000004000030002814002c002e0f000b013d640
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6a60027b961998009ee5cea60027b9400027acad900000008a04003000b7c1000c9eadf041680009ee5
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 846907476) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8666000329f53c800048301a0000162ed0c80004830001d654c08000016fb1a0001d5bec6b33c8000483
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6b400267de19d00099f7ceb400267dc068013d5b3d6a6000329c1680000caf05a004f72bed0c80099f7
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3550193126567) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4f53d627ab001600240010000), (unpackWindows 11 3 5 0x1ad6b3ad433ab432005b5a9e75386660b400030000), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 846907476) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3550193126567) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 19008303287
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd03f4cfd0ff403103c40cc000000c0f303f1
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc330f08033f0cfc3f
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 19008311287
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0c20f0803300c40f1000000c03300fd
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 19008319287
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3083c203f4cfdf3f403103c40cc000000c0f303f1
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f330cfc3300fc0ff
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 723471387
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c030c0003030000030003003300
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0c20338c0230c4f3100f4f02
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 755471387
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc303c0cf0000ccc00f00000300030030c0
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c080c203f803d30c43313cc4c02
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 828983387
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c337f0cd30037c00d0c33700310c0c7000c00000000c000c73031
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3f00cc03f30cfcfc0fe000cc00fe3030bc0c2303f8c033
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 838615387
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0203080ce00c4c310003000003000d
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 838695387
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31003030c00c40c00003000cc030c0
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0c20338c023cc403d0cf4f02
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 8524967387
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2033803300c4c3100030000030c02
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 21324967387
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31003030c00c40c00003000cc030c0
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03300fc0c23cc4c023c080ce
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 851367387
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303080ce3008c313cc4f020c330c000303000003000cc00031
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 854567387
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303080ce30083313cc4f0200c400c0c333000003000c300c31
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 8540967387
noncomputable def c179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03300c30330c00003000cc0000c
noncomputable def c179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bf31300bc31cc3003130c4f31
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c179tll c179tlr
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f0ccc00ff03cc33f338033033bf020308cc2333bc33
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c179t⟩
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tll.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlr.values = true := by
  decide +kernel
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 9820967387
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c4f03133030c00c030300031f0c03cc0030c03c00000000c00033000000c
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc030f000cc00ce0c3383033003083c023f00830020f0c4fc313c00830c2
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 21340967387
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3000cc0300c00003000cc030c0
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc7c310cc40310330cccf330c31
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c181tll c181tlr
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc3300ccc330ccccce33080cefc08c02f008f02030bcce
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 22620967387
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf13c0c4f331000c400cc03330303130033ccc000033c00000000c000f0300c30c
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc033f0c0cc3cce000cc3c33003383cc200f0800c23c008f3020c30830ce
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 8547367387
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0203080fe303003100030000030c31
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 9827367387
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0203080fe303003100030000030c31
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 11107367387
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f30080c203f803130c400c00030003030002
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 21347367387
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0c0c300c00003000cc030c0
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080fe00ccc0230c43313cc4f02
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 870615387
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0203080fe00c4c3100030000030c0d
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 8556967387
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0c203f803300c4c3100030000030c02
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 21356967387
noncomputable def c189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c003300c0c300c00003000cc030c0
noncomputable def c189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc43313cc4c313333ccc00c7c31
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c189tll c189tlr
noncomputable def c189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f80fe33f80c2f008f02fc08cc2
noncomputable def c189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f30cfc330ccfc3f
noncomputable def c189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c189trl c189trr
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c189t⟩
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tll.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tlr.values = true := by
  decide +kernel
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189trl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189trl.values = true := by
  decide +kernel
theorem c189trr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189trr.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c189trl c189trr (by decide +kernel) c189trl_closed c189trr_closed
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 883367387
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc333c000330c00003000cc003c0
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0c203f8c0230c43313cc4f02
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 886615387
noncomputable def c191tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x56ac54faa74c056ac54fb074cad6aceaa7d540ad6aceaa7d528ad6ac02a7d540056ac0000a74cad6ac0000052800006eaa7d71400006ec27d71400006000027140000000000100002ac000005080000602a7d714ad6ac02a7d528
noncomputable def c191tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x954fb09b10001502a7dd55056b50000a9b100000ec27d281000150000a9b1056b554faa9b1002ac9f613b740000000002281002ac00153b740012c02a7d8680012ceaa7d868002ac9f553b740000002a7d281
noncomputable def c191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1425779796) c191tll c191tlr
noncomputable def c191trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x2b500153ed6002b59f553ed600015ec27d63a0001502a7d63a00015eaa7d63a0000000153ed6056b554faa63a000150000263a056b50000a63a0000084fa530200000000453020000054fa5302000009f613ea6056b554fb063a
noncomputable def c191trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x15eaa76ab300015ec276ab3002b59f60eab3002b50014eab3002b59f54eab30001502a76ab3000000004ea9b0000054faea9b0000954fba662002b59f55365a002b59f61365a000009f7584830000084faea9b
noncomputable def c191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2976413726298) c191trl c191trr
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 94131182933) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xec27deaa7d02a7d54fba9f6139f5530015354fb054faa0000a0000200000), (unpackWindows 5 4 5 0x56b5002b5000150000900000), c191t⟩
theorem c191tll_closed : every (GhostNGram.checkLocal c191M c191S 3) c191tll.values = true := by
  decide +kernel
theorem c191tlr_closed : every (GhostNGram.checkLocal c191M c191S 3) c191tlr.values = true := by
  decide +kernel
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 3) c191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1425779796) c191tll c191tlr (by decide +kernel) c191tll_closed c191tlr_closed
theorem c191trl_closed : every (GhostNGram.checkLocal c191M c191S 3) c191trl.values = true := by
  decide +kernel
theorem c191trr_closed : every (GhostNGram.checkLocal c191M c191S 3) c191trr.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 3) c191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2976413726298) c191trl c191trr (by decide +kernel) c191trl_closed c191trr_closed
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 3) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 94131182933) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 8572967387
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c400c0c30031cc030c000030000c033c0
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ff80330fcc0fe3008f020308cfe
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 9852967387
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc430c00c4c31c3033c00003000cc0000c
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ff80330fcc0fe3008f020308cfe
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 21372967387
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c400c0c30031c3003c00003000cc033c0
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffe00cc3f303080fe3cc4c023c08cfe
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 787399427
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f310f0c433310c0c40c3c000c40c310fc00330003c003c0000000300000c00003c
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0f33000cc03ce03f380c33003380c0d003083ff10f3c433f1000340cce
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 790599427
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300d00034300d0ccc7303100cc73331000c4003c00cf030c00000030000f3003031
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccccf3003cc0033300ccc0f30333800ce3033800c20cc37330d03308ccce
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 793799427
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03300ccc00f300c0c00000030000030030c0
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0373331000340331000c43031cc0c43331
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c197tll c197tlr
noncomputable def c197trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xceccc0800c203308030200c34330dccc343302
noncomputable def c197trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc0f3033ccc03303338ccce000cc00f3
noncomputable def c197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c197trl c197trr
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197trl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trl.values = true := by
  decide +kernel
theorem c197trr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trr.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c197trl c197trr (by decide +kernel) c197trl_closed c197trr_closed
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 825799427
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c400dc3f0031c0c703c30f3c000000c0000f00fc
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0ccfc203fb0fe33083c230340c2c30b3c2
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part068
